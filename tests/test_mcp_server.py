"""Exercise real pipes with site-packages unavailable, plus protocol fault injection."""

import io
import json
import os
import select
import shutil
import subprocess
import sys
from pathlib import Path

from speccone import mcp_server as mcp
from speccone.canonical import digest
from speccone.checks import scan
from speccone.demo import VERSIONS, unpack
from speccone.diff import diff
from speccone.prompt_pack import build_packet

ROOT = Path(__file__).resolve().parents[1]
CLASS = ROOT / "tests/fixtures/typeclasses"
CMD = [sys.executable, "-E", "-B", "-S", "-m", "speccone", "mcp"]
NAMES = {"speccone_" + name for name in ("scan", "diff", "cone", "rlvr_check", "snippet")}


def request(i, method, **params):
    return dict(jsonrpc="2.0", id=i, method=method, params=params)


def call(i, name, **args):
    return request(i, "tools/call", name="speccone_" + name, arguments=args)


INIT = request(
    0,
    "initialize",
    protocolVersion="2025-06-18",
    capabilities={},
    clientInfo={"name": "test", "version": "1"},
)
READY = dict(jsonrpc="2.0", method="notifications/initialized")


def line(message):
    return (message if isinstance(message, bytes) else json.dumps(message).encode()) + b"\n"


def invoke(messages, *flags, env=None):
    completed = subprocess.run(
        [*CMD, *flags],
        input=b"".join(map(line, messages)),
        cwd=ROOT,
        env=env,
        capture_output=True,
        check=True,
        timeout=20,
    )
    assert not completed.stderr
    frames = completed.stdout.split(b"\n")
    assert not frames.pop()
    assert all(len(frame) < mcp.MAX_RESPONSE for frame in frames)
    return [json.loads(frame) for frame in frames]


def data(response):
    result = response["result"]
    assert not result["isError"]
    assert result["content"][0]["type"] == "text"
    content = result["content"][0]["text"]
    assert len(content.encode()) <= mcp.MAX_BYTES
    assert json.loads(content) == result["structuredContent"]
    return result["structuredContent"]


def test_live_session_without_sdk(tmp_path):
    unpack(tmp_path)
    old, new = VERSIONS[:2]
    shutil.copytree(CLASS / "clean", tmp_path / "classes")
    with subprocess.Popen(
        [*CMD, "--workspace-root", str(tmp_path)],
        cwd=ROOT,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as proc:

        def exchange(message):
            proc.stdin.write(line(message))
            proc.stdin.flush()
            assert select.select([proc.stdout], [], [], 10)[0], "missing newline or flush"
            frame = proc.stdout.readline()
            assert frame.endswith(b"\n") and len(frame) <= mcp.MAX_RESPONSE
            response = json.loads(frame)
            assert response["jsonrpc"] == "2.0" and response["id"] == message["id"]
            return response

        try:
            init = exchange(INIT)["result"]
            assert init["protocolVersion"] == "2025-06-18"
            assert init["serverInfo"]["name"] == "speccone" and "tools" in init["capabilities"]
            proc.stdin.write(line(READY))
            tools = exchange(request("discover", "tools/list"))["result"]["tools"]
            assert len(tools) == 5 and {tool["name"] for tool in tools} == NAMES
            for tool in tools:
                assert tool["inputSchema"]["type"] == "object"
                assert tool["inputSchema"]["additionalProperties"] is False
                assert tool["annotations"]["readOnlyHint"]
                assert "export" not in tool["inputSchema"]["properties"]
            assert exchange(request(2, "ping"))["result"] == {}
            report = data(
                exchange(call(3, "scan", root=old, mapping="speccone.json", backend="lean"))
            )
            assert report["summary"]["findings"] == 2 and report["diagnostics"] == []
            rows = report["ledger"]["rows"]
            assert (
                rows
                == scan(tmp_path / old, mapping=tmp_path / old / "speccone.json")["ledger"]["rows"]
            )
            assert report["ledger"]["row_digest"] == digest(rows)
            assert rows[0]["declared_scope"] == "full"
            delta = data(
                exchange(call(4, "diff", before_path=old, after_path=new, root="nextBound"))
            )
            assert delta == diff(tmp_path / old, tmp_path / new)
            assert delta["changes"][0]["change"] == "constructor_repair"
            packet = data(exchange(call(5, "cone", path="classes", root="checked", max_bytes=4096)))
            assert packet == build_packet(CLASS / "clean", "checked")
            assert packet["local_instances"][0]["candidates"][0]["name"] == "boundAt"
            assert packet["candidate_constructors"][0]["file"] == "Proofs.lean"
            rollout = data(
                exchange(
                    call(
                        6,
                        "rlvr_check",
                        theorem="t",
                        signature="True",
                        code="theorem t (h : True) : True := h",
                    )
                )
            )
            assert rollout["hard_reject"] and "R1" in rollout["codes"]
            assert rollout["reward_adjustment"] == -1
            snippet = data(
                exchange(
                    call(
                        7,
                        "snippet",
                        code="theorem t : False := by sorry",
                        expected_signature="True",
                    )
                )
            )
            assert snippet["signature"]["status"] == "mismatch"
            assert snippet["summary"]["status"] == "TRUST_BLOCK"
            assert snippet["findings"][0]["rule"] == "S0"
            assert exchange(call(8, "scan", root="../outside"))["error"]["code"] == -32602
            assert exchange(call(9, "scan", root=old, export="auto"))["error"]["code"] == -32602
            assert exchange(request("alive", "ping"))["result"] == {}
            proc.stdin.close()
            assert proc.wait(timeout=10) == 0
            assert proc.stdout.read() == proc.stderr.read() == b""
        finally:
            if proc.poll() is None:
                proc.kill()


def test_four_snapshots_and_instance_drift(tmp_path):
    unpack(tmp_path)
    paths = [tmp_path / v for v in VERSIONS]
    a, b = (shutil.copytree(CLASS / "clean", tmp_path / name) for name in ("a", "b"))
    shutil.copyfile(CLASS / "variants/Projection.lean", b / "Proofs.lean")
    pairs = [(paths[0], p) for p in paths[1:]] + [(a, b)]
    results = invoke(
        [INIT, READY]
        + [
            call(i, "diff", before_path=str(x), after_path=str(y))
            for i, (x, y) in enumerate(pairs, 1)
        ],
        "--workspace-root",
        str(tmp_path),
    )
    assert len(results) == 5
    for response, (x, y), expected in zip(
        results[1:],
        pairs,
        (
            "constructor_repair",
            "disclosure_narrowed",
            "dead_constructor_unlinked",
            "instance_changed",
        ),
        strict=True,
    ):
        result = data(response)
        assert result == diff(x, y)
        change = result["changes"][0]
        assert change["change"] == expected
        assert change["proof_closure_changed"] == (expected != "disclosure_narrowed")
    assert not change["root_proof_changed"]
    assert change["new_instances"][0]["candidates"][0]["reasons"] == ["unresolved_prerequisite"]


def test_rollout_context_and_software():
    source = (CLASS / "clean/Main.lean").read_text()
    files = {
        "Defs.lean": (CLASS / "clean/Defs.lean").read_text(),
        "Proofs.lean": (CLASS / "variants/Projection.lean").read_text(),
    }
    out = invoke(
        [
            INIT,
            call(
                1,
                "rlvr_check",
                theorem="checked",
                signature=source.split(":=")[0].splitlines()[-1],
                code=source,
                local_sources=files,
            ),
            call(2, "scan", root="tests/fixtures/software_bridge", backend="dafny"),
            call(3, "snippet", code="theorem t : True := trivial"),
            call(4, "scan", root="tests/fixtures/software_bridge", backend="auto"),
        ]
    )
    gate = data(out[1])
    assert gate["codes"] == ["R2", "R3"] and not gate["hard_reject"] and gate["reward"] == 1
    assert data(out[2])["summary"]["by_language"] == {"dafny": 8}
    assert data(out[3])["signature"] is None
    assert data(out[4])["summary"]["by_language"] == {"lean": 8, "dafny": 8, "verus": 8}


def test_wire_recovery_and_invalid_inputs():
    inputs = [
        (b"not-json", -32700),
        (b"\xff", -32700),
        (b'{"x":0,"x":1}', -32700),
        (b'{"z":NaN}', -32700),
        (b'{"x":"\\ud800"}', -32700),
        (b"x" * (mcp.MAX_REQUEST + 10), -32600),
        ([], -32600),
        ({"id": 3, "method": "ping"}, -32600),
        (request(None, "ping"), -32600),
        (request(False, "ping"), -32600),
        (request(3, "files/write"), -32601),
        (dict(request(4, "tools/list"), params=[]), -32602),
        (request(5, "tools/list", cursor="fake"), -32602),
        (call(6, "unknown"), -32602),
        (call(7, "scan"), -32602),
        (call(8, "scan", root=".", allow_auto_export=True), -32602),
        (call(9, "scan", root=True), -32602),
        (call(10, "scan", root=".", backend="shell"), -32602),
        (call(11, "snippet", code=" ", expected_signature="True"), -32602),
        (call(12, "snippet", code="t" * 64001), -32602),
        (call(13, "cone", path=".", root="foo", max_bytes=True), -32602),
        (
            call(
                14,
                "rlvr_check",
                theorem="t",
                signature="True",
                code="t",
                local_sources={"../T.lean": "bad"},
            ),
            -32602,
        ),
        (
            call(
                15,
                "rlvr_check",
                theorem="t",
                signature="True",
                code="t",
                local_sources={"Main.lean": "bad"},
            ),
            -32602,
        ),
    ]
    results = invoke(
        [
            INIT,
            READY,
            dict(jsonrpc="2.0", method="notifications/unknown"),
            *(m for m, _ in inputs),
            request(42, "ping"),
        ]
    )
    assert [r["error"]["code"] for r in results[1:-1]] == [code for _, code in inputs]
    assert results[-1] == {"jsonrpc": "2.0", "id": 42, "result": {}}


def test_internal_failure_stays_on_stderr(monkeypatch, capsys):
    def broken(**args):
        print("incidental output")
        raise RuntimeError("must stay private")

    monkeypatch.setattr(mcp, "_snippet", broken)
    stream = io.BytesIO(
        b"".join(map(line, [INIT, call(1, "snippet", code="x"), request(2, "ping")]))
    )
    output = io.BytesIO()
    mcp.serve(reader=stream, writer=output)
    init, failed, ping = map(json.loads, output.getvalue().splitlines())
    assert failed["error"] == {"code": -32603, "message": "Internal error"}
    assert failed["id"] == 1 and ping["result"] == {}
    assert "incidental output" in capsys.readouterr().err


def test_handshake_fallback_and_per_request_discovery():
    meta = {mcp.META + "protocolVersion": mcp.MODERN, mcp.META + "clientCapabilities": {}}
    responses = invoke(
        [
            request(1, "server/discover", _meta=meta),
            request(2, "tools/list", _meta=meta),
            request(3, "ping", _meta={**meta, mcp.META + "protocolVersion": "2099-01-01"}),
            request(4, "tools/list"),
            request(5, "initialize", protocolVersion="2099-01-01"),
            request(6, "tools/list"),
        ]
    )
    assert responses[0]["result"]["supportedVersions"] == [mcp.MODERN]
    assert responses[1]["result"]["resultType"] == "complete"
    assert responses[2]["error"]["code"] == -32022
    assert responses[3]["error"]["code"] == -32600
    assert responses[4]["result"]["protocolVersion"] == mcp.VERSIONS[0]
    assert "resultType" not in responses[5]["result"]


def test_jail_confines_all_companions_and_both_revisions(tmp_path):
    inside, outside = tmp_path / "jail", tmp_path / "jail-twin"
    inside.mkdir()
    outside.mkdir()
    unpack(inside)
    unpack(outside)
    folder = inside / VERSIONS[0]
    secret = outside / VERSIONS[0]
    (secret / "Secret.lean").write_text("theorem outsideCanary : True := trivial")
    (inside / "via-link").symlink_to(outside, target_is_directory=True)
    for name in ("linked-source", "linked-paper", "linked-map", "linked-doc", "linked-config"):
        project = shutil.copytree(folder, inside / name)
        if name == "linked-paper":
            (project / "paper").symlink_to(outside)
        else:
            filename = {
                "linked-source": "Secret.lean",
                "linked-map": "speccone.json",
                "linked-doc": "Claim.md",
                "linked-config": "lakefile.lean",
            }[name]
            (project / filename).unlink(missing_ok=True)
            (project / filename).symlink_to(secret / filename)
    escaped = shutil.copytree(folder, inside / "escape")
    mapping = json.loads((folder / "speccone.json").read_text())
    mapping[0]["file"] = str(secret / "Claim.md")
    (escaped / "speccone.json").write_text(json.dumps(mapping))
    requests = [
        *(
            call(i, "scan", root=p)
            for i, p in enumerate(
                (
                    str(secret),
                    "../jail-twin",
                    "via-link/" + VERSIONS[0],
                    "x\0y",
                    "linked-source",
                    "linked-config",
                ),
                1,
            )
        ),
        call(7, "scan", root=str(folder), mapping=str(secret / "speccone.json")),
        call(8, "scan", root=str(folder), mapping="..\\evil.json"),
        call(9, "scan", root=str(folder), mapping="foo\0.json"),
        call(10, "diff", before_path="linked-paper", after_path=str(folder)),
        call(11, "diff", before_path=str(folder), after_path="linked-map"),
        call(12, "diff", before_path=str(folder), after_path=str(secret)),
        call(13, "cone", path="linked-doc", root="nextBound"),
        call(14, "cone", path="escape", root="nextBound"),
        call(15, "cone", path="via-link/" + VERSIONS[0], root="outsideCanary"),
    ]
    out = invoke(
        [
            INIT,
            *requests,
            call(16, "scan", root=VERSIONS[0], mapping=VERSIONS[0] + "/speccone.json"),
        ],
        "--workspace-root",
        str(inside),
    )
    assert len(out) == len(requests) + 2
    assert all(r["error"]["code"] == -32602 for r in out[1:-1])
    assert "outsideCanary" not in json.dumps(out)
    assert data(out[-1])["ledger"]["rows"][0]["declared_scope"] == "full"


def test_oversize_input_and_nonregular_file(tmp_path):
    with (tmp_path / "Big.lean").open("wb") as f:
        f.truncate((8 << 20) + 1)
    os.mkfifo(tmp_path / "pipe.lean")
    out = invoke(
        [
            INIT,
            call(1, "scan", root="Big.lean"),
            call(2, "scan", root="pipe.lean"),
            request(3, "ping"),
        ],
        "--workspace-root",
        str(tmp_path),
    )
    assert out[1]["error"]["code"] == out[2]["error"]["code"] == -32602
    assert out[3]["result"] == {}


def test_export_requires_two_explicit_opt_ins(tmp_path):
    repo = tmp_path / "sample"
    repo.mkdir()
    (repo / "Main.lean").write_text("theorem t : True := trivial")
    (repo / "lakefile.toml").write_text('name = "sample"\n')
    for name in ("lake", "lean4export"):
        stub = tmp_path / name
        stub.write_text("#!/bin/sh\necho " + name + " >> calls\necho probe\nexit 3\n")
        stub.chmod(0o700)
    env = dict(os.environ, PATH=str(tmp_path), HOME=str(tmp_path), SPECCONE_IR_BACKEND="python")
    args = dict(root=str(repo))
    messages = [
        INIT,
        READY,
        request(1, "tools/list"),
        call(2, "scan", **args),
        call(3, "scan", **args, export="auto"),
    ]
    for flags in ([], ["--workspace-root", str(tmp_path), "--allow-auto-export"]):
        out = invoke(messages, *flags, env=env)
        assert data(out[2])["mode"] == "source"
        assert (
            out[3]["error"]["code"] == -32602
            and "--allow-auto-export" in out[3]["error"]["message"]
        )
        assert not (repo / "calls").exists() and not (tmp_path / ".cache").exists()
    out = invoke(messages, "--allow-auto-export", env=env)
    tool = next(t for t in out[1]["result"]["tools"] if t["name"] == "speccone_scan")
    assert not tool["annotations"]["readOnlyHint"]
    assert "auto_export" not in data(out[2])
    assert data(out[3])["auto_export"]["auto_export_status"] == "failed"
    assert (repo / "calls").read_text().splitlines() == ["lean4export", "lake"]


def test_no_id_never_executes_a_tool(tmp_path):
    notification = call(1, "scan", root=str(tmp_path), export="auto")
    del notification["id"]
    out = invoke([INIT, notification, request(2, "ping")], "--allow-auto-export")
    assert len(out) == 2 and out[-1]["result"] == {}


def test_mcp_caps_entire_rows_and_handles_unicode(tmp_path):
    path = tmp_path / "Main.lean"
    path.write_text("".join(f"theorem t{i} : 1 ≤ 1 := by decide\n" for i in range(90)))
    before = path.read_bytes()
    out = invoke(
        [
            INIT,
            call(1, "scan", root="."),
            call(2, "cone", path="Main.lean", root="t0", max_bytes=2048),
            request(3, "ping"),
        ],
        "--workspace-root",
        str(tmp_path),
    )
    result = data(out[1])
    assert result["summary"]["roots"] == 90 and result["truncated"]
    assert len(result["ledger"]["rows"]) + result["omitted"]["rows"] == 90
    assert "row_digest" not in result["ledger"]
    assert result["ledger"]["full_row_digest"] == scan(path)["ledger"]["row_digest"]
    assert len(out[2]["result"]["content"][0]["text"].encode()) <= 2048
    assert "≤" in data(out[2])["refutation_contract"]["lean_skeleton"]
    assert path.read_bytes() == before and list(tmp_path.iterdir()) == [path]


def test_jailed_file_must_have_one_link(tmp_path):
    project = tmp_path / "project"
    project.mkdir()
    other = tmp_path / "outside"
    other.write_text("theorem canary : True := trivial")
    os.link(other, project / "Linked.lean")
    result = invoke([INIT, call(1, "scan", root=".")], "--workspace-root", str(project))
    assert result[1]["error"]["code"] == -32602 and "canary" not in str(result)
