"""Offline web regression tests. Real local engine, no Lean or live GitHub access."""

from __future__ import annotations

import asyncio
import gzip
import http.client
import io
import json
import socket
import stat
import struct
import tarfile
import tempfile
import time
import zipfile
from html import unescape
from html.parser import HTMLParser
from pathlib import Path

import pytest
import yaml

from hf_space import app, local_server, service
from hf_space import engine_bridge as bridge
from hf_space import safe_fetch as safe
from hf_space import ui_renderer as ui

ROOT = Path(__file__).resolve().parents[1]
SPACE = ROOT / "hf_space"
SNAPS = [SPACE / "_speccone/snapshots" / name for name in bridge.demo.VERSIONS]
URL = "https://github.com/org-1/example.lean"
SOURCE = b"theorem t : True := True.intro\n"


def packed(items, kind="tar"):
    out = io.BytesIO()
    if kind == "zip":
        with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED) as z:
            for name, data in items:
                z.writestr(name, data)
    else:
        with tarfile.open(fileobj=out, mode="w:gz") as z:
            for name, data in items:
                item = name if isinstance(name, tarfile.TarInfo) else tarfile.TarInfo(name)
                item.size = len(data)
                z.addfile(item, io.BytesIO(data))
    return out.getvalue()


def project(index):
    return packed([(f"repo-{index}/{f.name}", f.read_bytes()) for f in SNAPS[index].iterdir()])


def blocked(*a, **kw):
    pytest.fail("Unexpected network, command or project-code execution")


@pytest.fixture(autouse=True)
def reset(monkeypatch):
    safe._CACHE.clear()
    monkeypatch.setattr(safe, "_COOLDOWN", 0.0)
    monkeypatch.setattr(safe, "_download", blocked)
    yield
    safe._CACHE.clear()


@pytest.mark.parametrize(
    "url",
    [
        "",
        None,
        123,
        "file:///etc/passwd",
        "http://github.com/a/b",
        "https://github.com/a/b/",
        "https://127.0.0.1/a/b",
        "https://[::1]/a/b",
        "https://169.254.169.254/a/b",
        "https://github.com.evil.example/a/b",
        "https://evil.example" + "@github.com/a/b",
        "https://github.com" + "@evil.example/a/b",
        "https://github.com:443/a/b",
        "https://github.com/a.b/c",
        "https://github.com/a/..",
        "https://github.com/a/b.git",
        "https://github.com/a//b",
        "https://github.com/a/b/../../evil",
        "https://github.com/a/b?x",
        "https://github.com/a/b#x",
        "https://github.com/a/b/tree/main",
        "https://github.com/a/%2E%2e",
        "https://github.com\\@evil.example/a/b",
        "https://gіthub.com/a/b",
        URL + "\r\nHost: example.org",
        URL + "\n",
        URL + "\0",
        " " + URL,
        URL + "%2F",
        "https://github.com/" + "a" * 40 + "/b",
    ],
)
def test_reject_malformed_repo_before_network(url):
    with pytest.raises(safe.WebError), safe.fetch_github_repo(url):
        pass


@pytest.mark.parametrize(
    "ref",
    [
        "../main",
        ".hidden",
        "a..b",
        "a/b.lock",
        "tmp//main",
        "/abs",
        "refs/heads/%2e",
        "a?b",
        "a#b",
        "\\x",
        "//127.0.0.1",
        "x\n",
        "--cmd",
        "x" * 129,
        12,
    ],
)
def test_ref(ref):
    with pytest.raises(safe.WebError):
        safe.validate_github_url(URL, ref)


@pytest.mark.parametrize("ref", [None, "", "main", "a" * 40, "fix/final-1.0", "topic_f/one"])
def test_valid_ref(ref):
    assert safe.validate_github_url(URL, ref) == ("org-1", "example.lean", ref or "HEAD")


@pytest.mark.parametrize(
    "ip",
    [
        "10.0.0.1",
        "127.0.0.2",
        "169.254.169.254",
        "0.0.0.0",
        "192.168.0.1",
        "172.17.0.1",
        "100.64.0.1",
        "192.0.2.3",
        "224.0.0.1",
        "fc00::1",
        "fe80::1",
        "::",
        "::1",
        "::ffff:127.0.0.1",
        "64:ff9b::7f00:1",
        "2002:7f00:1::",
    ],
)
def test_reject_mixed_or_nonpublic_dns(monkeypatch, ip):
    answers = [
        (socket.AF_INET, 1, 6, "", ("140.82.113.9", 443)),
        (socket.AF_INET6 if ":" in ip else socket.AF_INET, 1, 6, "", (ip, 443)),
    ]
    monkeypatch.setattr(socket, "getaddrinfo", lambda *a, **k: answers)
    with pytest.raises(safe.WebError, match="safe public"):
        safe._resolve()


class FakeResponse(io.BytesIO):
    def __init__(self, status=200, body=b"ok", **headers):
        super().__init__(body)
        self.status = status
        self.headers = headers

    def getheader(self, key, default=None):
        return self.headers.get(key, default)


class FakeSocket:
    def settimeout(self, timeout):
        assert 0 < timeout <= 12


@pytest.mark.parametrize(
    "status,expected",
    [
        (301, 502),
        (302, 502),
        (307, 502),
        (308, 502),
        (403, 429),
        (429, 429),
        (404, 404),
        (500, 502),
    ],
)
def test_redirects_never_followed_and_clear_rate_limit(status, expected):
    response = FakeResponse(status, Location="https://internal.invalid")
    with pytest.raises(safe.WebError) as error:
        safe._read_response(response, FakeSocket(), time.monotonic() + 1)
    assert error.value.status == expected and response.tell() == 0
    if expected == 429:
        assert "later" in str(error.value)
        with pytest.raises(safe.WebError, match="rate limiting"), safe.fetch_github_repo(URL):
            pass


@pytest.mark.parametrize(
    "headers,body",
    [
        ({"Content-Length": "5"}, b""),
        ({}, b"01234"),
        ({"Content-Length": "3"}, b"x"),
        ({"Content-Encoding": "gzip"}, b"x"),
        ({"Content-Length": "2,2"}, b"ok"),
        ({"Content-Length": "2", "Transfer-Encoding": "chunked"}, b"ok"),
    ],
)
def test_response_cap_with_or_without_headers(monkeypatch, headers, body):
    monkeypatch.setattr(safe, "MAX_ARCHIVE_BYTES", 4)
    with pytest.raises(safe.WebError):
        safe._read_response(FakeResponse(body=body, **headers), FakeSocket(), time.monotonic() + 1)


def test_download_deadline():
    with pytest.raises(safe.WebError) as error:
        safe._read_response(FakeResponse(), FakeSocket(), time.monotonic() - 1)
    assert error.value.status == 504


def test_valid_cache_lru_and_cleanup(monkeypatch):
    calls = []
    archive = project(0)

    def download(owner, repo, ref, end):
        calls.append(ref)
        return archive

    monkeypatch.setattr(safe, "_download", download)
    monkeypatch.setattr(safe, "CACHE_SIZE", 2)
    for ref in ["a", "b", "a", "c", "b"]:
        with safe.fetch_github_repo(URL, ref) as path:
            assert (path / "Main.lean").exists()
        assert not path.exists()
    assert calls == ["a", "b", "c", "b"]
    monkeypatch.setattr(safe, "CACHE_BYTES", len(archive))
    with safe.fetch_github_repo(URL, "d"):
        assert len(safe._CACHE) == 1
    monkeypatch.setattr(safe, "CACHE_TTL", -1)
    with safe.fetch_github_repo(URL, "e"), safe.fetch_github_repo(URL, "e"):
        assert calls[-2:] == ["e", "e"]


@pytest.mark.parametrize("kind", ["tar", "zip"])
@pytest.mark.parametrize(
    "name",
    [
        "../escape.lean",
        "a/../../file",
        "/absolute.lean",
        "C:/evil.lean",
        "d\\file.lean",
        "dir/./x.lean",
        "d//x",
        "A\nB.lean",
        "path/..",
        "a/\u202eb",
    ],
)
def test_slip_no_residue(tmp_path, monkeypatch, kind, name):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))
    data = packed([("safe.lean", SOURCE), (name, b"x")], kind)
    with pytest.raises(safe.WebError), safe.extract_archive(data):
        pass
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize(
    "member_type",
    [tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.FIFOTYPE, tarfile.CHRTYPE, tarfile.BLKTYPE],
)
def test_no_tar_links_or_devices(member_type):
    item = tarfile.TarInfo("any")
    item.type = member_type
    if member_type in (tarfile.LNKTYPE, tarfile.SYMTYPE):
        item.linkname = "../outside"
    with (
        pytest.raises(safe.WebError),
        safe.extract_archive(packed([(item, b""), ("any/t.lean", SOURCE)])),
    ):
        pass


def test_zip_symlink():
    info = zipfile.ZipInfo("dir")
    info.create_system = 3
    info.external_attr = (stat.S_IFLNK | 0o777) << 16
    data = packed([(info, b"../"), ("dir/Main.lean", SOURCE)], "zip")
    with pytest.raises(safe.WebError, match="Links"), safe.extract_archive(data):
        pass


@pytest.mark.parametrize("kind", ["tar", "zip"])
def test_duplicates_and_bombs(monkeypatch, kind):
    with (
        pytest.raises(safe.WebError),
        safe.extract_archive(packed([("A.lean", SOURCE), ("a.lean", SOURCE)], kind)),
    ):
        pass
    monkeypatch.setattr(safe, "MAX_EXPANDED_BYTES", 100_000)
    bomb = packed([("t.lean", SOURCE), ("ignored.bin", b"0" * 110_000)], kind)
    assert len(bomb) < 5000
    with pytest.raises(safe.WebError) as error, safe.extract_archive(bomb):
        pass
    assert error.value.status == 413


def test_real_caps():
    assert safe.MAX_ARCHIVE_BYTES <= 25_000_000
    assert safe.MAX_FILES <= 1500 and safe.MAX_LEAN_LINES <= 250_000 and safe.TIMEOUT <= 12
    with (
        pytest.raises(safe.WebError) as error,
        safe.extract_archive(b"a" * (safe.MAX_ARCHIVE_BYTES + 1)),
    ):
        pass
    assert error.value.status == 413
    with (
        pytest.raises(safe.WebError),
        safe.extract_archive(gzip.compress(b"x" * 25_000_001, compresslevel=1)),
    ):
        pass
    data = packed([(str(i), b"") for i in range(1500)] + [("a.lean", SOURCE)])
    with pytest.raises(safe.WebError, match="1,500"), safe.extract_archive(data):
        pass


@pytest.mark.parametrize("kind", ["tar", "zip"])
@pytest.mark.parametrize("linebreak", [b"\n", b"\r", b"\r\n"])
def test_aggregate_line_limit_and_no_last_newline(kind, linebreak):
    files = [("a.lean", linebreak * 249999), ("b.lean", b"last")]
    with safe.extract_archive(packed(files, kind)) as path:
        assert (path / "b.lean").read_bytes() == b"last"
    with (
        pytest.raises(safe.WebError, match="250,000"),
        safe.extract_archive(packed(files + [("c.lean", SOURCE)], kind)),
    ):
        pass


def test_forged_zip_count_and_invalid_compression():
    data = bytearray(packed([("one", b""), ("t.lean", SOURCE)], "zip"))
    struct.pack_into("<HH", data, len(data) - 14, 1, 1)
    with pytest.raises(safe.WebError), safe.extract_archive(bytes(data)):
        pass
    for content in (
        b"",
        b"PK",
        b"\x1f\x8btest",
        b"plain",
        b"PK\x05\x06",
        packed([("data.txt", b"")]),
    ):
        with pytest.raises(safe.WebError), safe.extract_archive(content):
            pass


def test_no_project_execution_no_nested_archive(monkeypatch):
    for target in ("subprocess.Popen", "os.system", "urllib.request.urlopen", "socket.getaddrinfo"):
        monkeypatch.setattr(target, blocked)
    data = packed(
        [
            ("root/Main.lean", SOURCE + b'#eval IO.println "ignored"\n'),
            ("root/engine_bridge.py", b"raise RuntimeError()"),
            ("root/nested.tar.gz", project(0)),
            ("root/.env", b"secret"),
        ]
    )
    with safe.extract_archive(data) as path:
        assert [p.name for p in path.iterdir()] == ["Main.lean"]
        assert bridge.scan_uploaded_or_fetched_dir(path)["summary"]["files"] == 1
    assert not path.exists()


def test_local_path_safety_and_mapping(tmp_path):
    src = tmp_path / "tree"
    src.mkdir()
    (src / "Main.lean").write_bytes(SOURCE)
    target = tmp_path / "elsewhere.md"
    target.write_text("secret is not report data")
    link = src / "link"
    link.symlink_to(target)
    with pytest.raises(safe.WebError, match="Links"):
        bridge.scan_uploaded_or_fetched_dir(src)
    link.unlink()
    (src / "speccone.json").write_text(json.dumps([{"file": "../elsewhere.md", "roots": ["t"]}]))
    with pytest.raises(safe.WebError, match="Unsafe"):
        bridge.scan_uploaded_or_fetched_dir(src)


class AuditHTML(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.tags = []
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        self.tags.append(tag)
        assert not any(name.lower().startswith("on") for name, _ in attrs)
        for name, value in attrs:
            if name in ("href", "src") and value:
                assert not value.startswith("javascript:")


def test_demo_no_network_no_command_and_evidence_consistency(monkeypatch):
    for target in (
        "socket.socket",
        "socket.getaddrinfo",
        "subprocess.Popen",
        "urllib.request.urlopen",
    ):
        monkeypatch.setattr(target, blocked)
    bridge._showcase.cache_clear()
    start = time.perf_counter()
    demo = bridge.run_builtin_showcase()
    assert time.perf_counter() - start < 0.2
    assert [v["label"] for v in demo["versions"]] == [
        "OPEN INPUT",
        "REPAIR CANDIDATE",
        "DISCLOSED INPUT",
        "UNLINKED",
    ]
    rows = [v["ledger"]["rows"][0] for v in demo["versions"]]
    assert [r["outcome"] for r in rows] == ["REVIEW"] * 4
    assert rows[0]["assumption_tree"][0]["uses"][0]["evidence"]["field"] == "upper"
    assert rows[1]["reachable_producers"][0]["file"] == "Repair.lean"
    assert rows[2]["declared_scope"] == "reduction"
    assert demo["repair"]["changes"][0]["change"] == "constructor_repair"
    assert demo["disclosure"]["changes"][0]["change"] == "disclosure_narrowed"
    assert demo["trap"]["changes"][0]["change"] == "dead_constructor_unlinked"
    assert all(c["change"] != "constructor_repair" for c in demo["trap"]["changes"])
    assert rows[3]["proof_closure_digest"] != rows[1]["proof_closure_digest"]
    demo["versions"].clear()
    assert len(bridge.run_builtin_showcase()["versions"]) == 4


def test_all_views_and_action(monkeypatch):
    monkeypatch.delenv("SPECCONE_GITHUB_URL", raising=False)
    html = ui.page(bridge.run_builtin_showcase()["html"])
    assert all(tab in html for tab in ui.TABS)
    assert ui.BANNER in html and "What Changed in the Proof?" in html
    for term in [
        "Proof Nutrition Label",
        "P0_SIGNAL",
        "TRUST_BLOCK",
        "HONEST_PARTIAL",
        "HONEST_CONDITIONAL",
        "UNCONDITIONAL",
        "Semantic Cone",
        "Nat.le_succ",
    ]:
        assert term in html
    tags = AuditHTML(html).tags
    assert tags.count("form") == 3 and tags.count("script") == 1 and "img" not in tags
    assert "fetch(" not in bridge.run_builtin_showcase()["html"]
    assert len(ui.ACTION.splitlines()) == 5 and "contents: read" in ui.ACTION
    assert "Star on GitHub" not in html
    monkeypatch.setenv("SPECCONE_GITHUB_URL", 'https://github.com/test/name" onclick="x')
    assert "Star on GitHub" not in ui.top()
    monkeypatch.setenv("SPECCONE_GITHUB_URL", URL)
    assert f'href="{URL}"' in ui.top()


@pytest.mark.parametrize(
    "pin",
    [None, "", "main", "0" * 40, "abc123", "g" * 40, "abc1" * 10 + "\n", 'x" onclick="bad', "abc1" * 11],
)
def test_workflow_requires_commit(monkeypatch, pin):
    if pin is None:
        monkeypatch.delenv("SPECCONE_WORKFLOW_SHA", raising=False)
    else:
        monkeypatch.setenv("SPECCONE_WORKFLOW_SHA", pin)
    header = ui.top()
    assert "examples/render_ci.py" in header
    assert 'id="action-code"' not in header and 'data-action="copy"' not in header
    assert 'id="copy-status"' in header and 'onclick=' not in header


@pytest.mark.parametrize("pin", ["abcd0192" * 5, "ABCD0192" * 5])
def test_workflow_copy_uses_configured_commit(monkeypatch, pin):
    monkeypatch.setenv("SPECCONE_WORKFLOW_SHA", pin)
    header = ui.top()
    assert 'data-action="copy"' in header and "examples/render_ci.py" not in header
    snippet = unescape(header.split('<pre id="action-code">')[1].split("</pre>")[0])
    assert len(snippet.splitlines()) == 5 and header.count(pin.lower()) == 1
    job = yaml.safe_load(snippet)
    assert job["permissions"] == {"contents": "read"}
    assert job["on"] == ["push", "pull_request"]
    path = "formalaudit/formalaudit/.github/workflows/speccone-audit.yml"
    assert job["jobs"] == {"audit": {"uses": f"{path}@{pin.lower()}"}}


def test_actual_ledger_markdown_sarif_and_diff():
    result = bridge.scan_uploaded_or_fetched_dir(SNAPS[0])
    assert result["ledger"]["schema"] == "lsa.ledger/2.0"
    assert result["summary"]["status"] == "P0_SIGNAL"
    assert "StepBound" in result["markdown"] and "StepBound" in result["html"]
    assert "Main.lean" in result["markdown"]
    assert result["sarif"]["version"] == "2.1.0"
    results = result["sarif"]["runs"][0]["results"]
    assert {entry["ruleId"] for entry in results} == {"SpecCone/S1", "SpecCone/S2"}
    assert str(ROOT) not in json.dumps(result)
    for entry in results:
        loc = entry["locations"][0]["physicalLocation"]
        assert loc["region"]["startLine"] > 0 and not loc["artifactLocation"]["uri"].startswith("/")
    fixed = bridge.diff_two_dirs(*SNAPS[:2])
    assert fixed["diff"]["changes"][0]["change"] == "constructor_repair"
    assert fixed["before"]["cones"]["nextBound"]["statement"] == ["StepBound"]
    assert "stepBound" in fixed["after"]["cones"]["nextBound"]["proof"]
    assert "Repair.lean:3" in fixed["html"] and "Semantic Cone" in fixed["html"]
    changed = bridge.diff_two_dirs(SNAPS[0], SNAPS[2])["diff"]["changes"][0]
    assert not changed["proof_changed"] and changed["disclosure_changed"]


@pytest.mark.parametrize(
    "expected,code,status",
    [
        ("theorem t (n : Nat) : n = n", "theorem t (n : Nat) : n = n := rfl", "match"),
        ("theorem t : True", "theorem t (h : True) : True := h", "mismatch"),
        ("True", "theorem t : True := by sorry", "match"),
        ("True", "theorem t (h : True) : True := h", "mismatch"),
        ("True", "def one := 1", "unresolved"),
        ("True", "theorem t : True := trivial\ntheorem u : True := trivial", "unresolved"),
        ("True", "theorem t : True", "unresolved"),
        ("theorem t : True", "theorem t : False := sorry", "mismatch"),
    ],
)
def test_snippet_signatures(expected, code, status):
    out = bridge.check_single_snippet(code, expected)
    assert out["signature"]["status"] == status
    assert out["summary"]["status"] in {"TRUST_BLOCK", "P0_SIGNAL", "REVIEW"}
    if "sorry" in code:
        assert out["summary"]["status"] == "TRUST_BLOCK"
    if "h : True" in code:
        assert out["summary"]["status"] == "P0_SIGNAL"


def test_xss_in_identifier_tex_file_and_signature(tmp_path):
    attack = '</summary><img src=x onerror="alert(1)"><script>throw 1</script>'
    text = f"theorem «{attack}» : True := by sorry"
    result = bridge.check_single_snippet(text, attack)
    assert "img" not in AuditHTML(result["html"]).tags and "&lt;img" in result["html"]
    assert attack not in result["html"]
    root = tmp_path / "repo"
    root.mkdir()
    (root / "<body onload=alert(1)>.lean").write_text(text)
    tex = r"\begin{theorem}\label{x}" + attack + r"\end{theorem}"
    result = bridge.scan_uploaded_or_fetched_dir(root, tex)
    assert result["summary"]["paper"] and str(tmp_path) not in json.dumps(result)
    assert result["ledger"]["rows"]
    assert any(attack in r["quote"] for r in result["ledger"]["rows"])
    for html in [result["html"], bridge.diff_two_dirs(SNAPS[1], root)["html"]]:
        assert not {"script", "img", "body"}.intersection(AuditHTML(html).tags)
        assert attack not in html
    assert all(
        line.startswith("    ") for line in result["markdown"].splitlines() if "<img" in line
    )
    assert "<body" not in json.dumps(result["sarif"])


def test_lean_source_and_split_c_fixtures():
    l2 = ROOT / "lean_meta"
    case = ROOT / "tests/fixtures/anchored_interval"
    report = bridge.scan_uploaded_or_fetched_dir(l2)
    assert report["summary"]["declarations"] > 0
    assert report["summary"]["roots"] == 0 and "No public" in report["html"]
    variants = sorted(case.glob("V*"))
    assert len(variants) == 4
    for folder in variants:
        result = bridge.scan_uploaded_or_fetched_dir(folder, (folder / "claim.tex").read_text())
        assert result["summary"]["paper"] and result["summary"]["files"] >= 5
        assert "Study.certified" in {r["root_name"] for r in result["ledger"]["rows"]}
    delta = bridge.diff_two_dirs(variants[0], variants[2])["diff"]["changes"]
    assert any(d["root"] == "Study.certified" and d["proof_changed"] for d in delta)


@pytest.fixture
def serve():
    with local_server.make_server(0) as server:
        server.timeout = 3

        def request(path, data=None, headers=None, method=None):
            conn = http.client.HTTPConnection("127.0.0.1", server.server_port, timeout=6)
            fields = dict(headers or {})
            if isinstance(data, dict):
                data = service.encode(data)
            if data is not None:
                fields.setdefault("Content-Type", "application/json")
            conn.request(
                method or ("GET" if data is None else "POST"), path, body=data, headers=fields
            )
            server.handle_request()
            with conn.getresponse() as response:
                body = response.read()
                return response.status, dict(response.getheaders()), body

        yield request


def test_http_server_serial_worker_and_security_headers(serve):
    status, headers, doc = serve("/")
    assert status == 200 and all(tab in doc.decode() for tab in ui.TABS)
    assert headers["X-Frame-Options"] == "DENY"
    assert headers["Cache-Control"].startswith("no-store")
    assert "unsafe-inline" not in headers["Content-Security-Policy"]
    assert local_server._hash(ui.JS) in headers["Content-Security-Policy"]
    assert serve("/", method="HEAD")[2] == b""
    assert serve("/healthz")[0] == 200
    assert serve("/api/showcase")[0] == 200
    assert serve("/../service.py")[0] == 404
    assert serve("/api/audit", {"url": "file:///etc/hosts"})[0] == 400
    assert serve("/api/diff", {"before_url": URL, "after_url": "http://127.0.0.1/"})[0] == 400
    status, _, body = serve(
        "/api/snippet", {"lean_code": "theorem privateExample : True := by sorry"}
    )
    assert status == 200 and json.loads(body)["summary"]["status"] == "TRUST_BLOCK"
    assert b"privateExample" not in serve("/api/showcase")[2]
    assert b"privateExample" not in serve("/")[2]
    data = (0).to_bytes(4, "big") + project(1)
    status, _, body = serve("/api/upload", data, {"Content-Type": "application/octet-stream"})
    assert status == 200 and json.loads(body)["summary"]["files"] == 3


@pytest.fixture
def offline_github(monkeypatch):
    async def in_process(route, raw, end):
        return service.process(route, raw, end)

    monkeypatch.setattr(service.runner, "run", in_process)
    monkeypatch.setattr(
        safe,
        "_download",
        lambda owner, repo, ref, end: project({"a": 0, "b": 1, "c": 2, "d": 3}[ref]),
    )


def test_http_valid_audit_and_compare(serve, offline_github):
    status, _, body = serve("/api/audit", {"url": URL, "ref": "a"})
    assert status == 200 and json.loads(body)["summary"]["status"] == "P0_SIGNAL"
    for ref, expected in [
        ("b", "constructor_repair"),
        ("c", "disclosure_narrowed"),
        ("d", "dead_constructor_unlinked"),
    ]:
        status, _, body = serve(
            "/api/diff", {"before_url": URL, "before_ref": "a", "after_ref": ref}
        )
        assert status == 200
        result = json.loads(body)
        assert result["diff"]["changes"][0]["change"] == expected
        assert "What Changed in the Proof?" in result["html"]


@pytest.mark.parametrize(
    "route,body,headers,status",
    [
        ("/api/snippet", b"{", {}, 400),
        ("/api/snippet", b"[]", {}, 400),
        ("/api/snippet", b'{"lean_code":"t","lean_code":"x"}', {}, 400),
        ("/api/snippet", {"lean_code": 3}, {}, 400),
        ("/api/snippet", {"lean_code": " "}, {}, 400),
        ("/api/snippet", {"lean_code": "x" * 64001}, {}, 413),
        ("/api/audit", {"url": "local", "path": "/etc"}, {}, 400),
        ("/api/audit", {}, {"Origin": "https://other.example"}, 403),
        ("/api/audit", {}, {"Host": "other.example"}, 403),
        ("/api/audit", {}, {"Content-Type": "text/plain"}, 415),
        ("/api/audit", {}, {"Sec-Fetch-Site": "cross-site"}, 403),
        ("/api/audit", {}, {"Content-Length": "25000001"}, 413),
        ("/api/audit", {}, {"Transfer-Encoding": "chunked"}, 400),
        ("/api/upload", b"12345", {"Content-Type": "application/octet-stream"}, 413),
        ("/api/upload", b"\0\0\0\0bad", {"Content-Type": "application/octet-stream"}, 400),
        ("/api/unknown", {}, {}, 404),
    ],
)
def test_reject_bad_http_requests(serve, offline_github, route, body, headers, status):
    code, fields, payload = serve(route, body, headers)
    assert code == status and "error" in json.loads(payload)
    assert b"Traceback" not in payload and "Access-Control-Allow-Origin" not in fields


def test_serial_timeout_cleanup_and_recovery(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))
    worker = service.SerialRunner()

    async def run():
        body = service.encode({"lean_code": "theorem hello : True := True.intro"})
        worker.busy = True
        assert (await worker.run("/api/snippet", body, time.monotonic() + 1))[0] == 429
        worker.busy = False
        assert (await worker.run("/api/snippet", body, time.monotonic() + 0.001))[0] == 504
        assert worker.child is None
        assert list(tmp_path.glob("sc-job-*")) == []
        status, payload = await worker.run("/api/snippet", body, time.monotonic() + 5)
        assert status == 200 and json.loads(payload)["summary"]["roots"] == 1
        assert list(tmp_path.glob("sc-job-*")) == []

    try:
        asyncio.run(run())
    finally:
        worker.close()


def test_gradio_config_and_routes(offline_github):
    pytest.importorskip("gradio")
    import httpx

    demo = app.build_demo()
    labels = [c["props"]["label"] for c in demo.config["components"] if c["type"] == "tabitem"]
    assert labels == list(ui.TABS)
    mounted = app.create_app()

    async def run():
        transport = httpx.ASGITransport(app=mounted)
        async with httpx.AsyncClient(transport=transport, base_url="http://testserver") as client:
            assert (await client.get("/")).status_code == 200
            assert (await client.get("/healthz")).status_code == 200
            show = (await client.get("/api/showcase")).json()
            assert [v["id"] for v in show["versions"]] == list(bridge.demo.VERSIONS)
            assert show["versions"][0]["label"] == "OPEN INPUT"
            assert show["trap"]["changes"][0]["change"] == "dead_constructor_unlinked"
            for route, payload in [
                ("audit", {"url": URL, "ref": "a"}),
                ("diff", {"before_url": URL, "before_ref": "a", "after_ref": "b"}),
                ("snippet", {"lean_code": "theorem t : True := trivial"}),
            ]:
                response = await client.post("/api/" + route, json=payload)
                assert response.status_code == 200 and response.json()["html"]
                assert "no-store" in response.headers["cache-control"]
            report = await client.post(
                "/api/upload",
                content=bytes(4) + project(0),
                headers={"content-type": "application/octet-stream"},
            )
            assert report.json()["summary"]["status"] == "P0_SIGNAL"
            first = project(0)
            response = await client.post(
                "/api/diff-upload",
                content=len(first).to_bytes(4, "big") + first + project(3),
                headers={"content-type": "application/octet-stream"},
            )
            assert response.json()["diff"]["changes"][0]["change"] == "dead_constructor_unlinked"
            assert (await client.get("/gradio_api/file=README.md")).status_code == 404
            assert (await client.post("/gradio_api/upload", content=b"no")).status_code == 404
            assert (
                await client.post(
                    "/api/snippet", json={}, headers={"Origin": "https://evil.invalid"}
                )
            ).status_code == 403

    asyncio.run(run())


def test_local_two_archive_diff_and_malformed_second(serve):
    headers = {"Content-Type": "application/octet-stream"}
    first = project(0)
    prefix = len(first).to_bytes(4, "big") + first
    status, _, body = serve("/api/diff-upload", prefix + project(1), headers)
    assert status == 200
    report = json.loads(body)
    assert report["diff"]["changes"][0]["change"] == "constructor_repair"
    assert "Semantic Cone" in report["html"]
    assert serve("/api/diff-upload", prefix, headers)[0] == 413
    malformed = packed([("../unsafe.lean", SOURCE)], "zip")
    assert serve("/api/diff-upload", prefix + malformed, headers)[0] == 400
    assert serve("/api/diff-upload", prefix + project(2), headers)[0] == 200


def test_no_ip_redial_or_proxy(monkeypatch, download=safe._download):
    resolved = []

    def resolve(host, port, **kwargs):
        resolved.append((host, port))
        return [(socket.AF_INET, 1, 6, "", ("140.82.113.9", 443))]

    class Pinned(FakeSocket):
        def __enter__(self):
            return self

        def __exit__(self, *args):
            pass

        def connect(self, address):
            assert address == ("140.82.113.9", 443)

        def wrap_socket(self, stream, server_hostname):
            assert stream is self and server_hostname == "codeload.github.com"
            return self

    class Connection:
        def __init__(self, host, **opts):
            assert host == "codeload.github.com" and 0 < opts["timeout"] < 12

        def request(self, method, path, headers):
            assert self.sock is sock and method == "GET"
            assert path == "/org-1/example.lean/tar.gz/topic/fix"
            assert "Authorization" not in headers

        def getresponse(self):
            return FakeResponse()

        def close(self):
            pass

    sock = Pinned()
    monkeypatch.setenv("HTTPS_PROXY", "http://invalid.example")
    monkeypatch.setattr(socket, "getaddrinfo", resolve)
    monkeypatch.setattr(socket, "socket", lambda *a: sock)
    monkeypatch.setattr(safe.ssl, "create_default_context", lambda: sock)
    monkeypatch.setattr(http.client, "HTTPSConnection", Connection)
    assert download(*safe.validate_github_url(URL, "topic/fix"), time.monotonic() + 2) == b"ok"
    assert resolved == [("codeload.github.com", 443)]


def test_staged_package_header_and_assets():
    readme = (SPACE / "README.md").read_text()
    front = readme.split("---")[1]
    assert "sdk: gradio" in front and "app_file: app.py" in front
    version = next(
        line.split("==")[1]
        for line in (SPACE / "requirements.txt").read_text().splitlines()
        if line.startswith("gradio==")
    )
    assert f'sdk_version: "{version}"' in front
    from ci.sync_space import sources

    for source, staged in sources():
        assert staged.read_bytes() == source.read_bytes()


def test_app_without_gradio_uses_loopback_server(monkeypatch):
    monkeypatch.delenv("SPACE_ID", raising=False)
    monkeypatch.setenv("PORT", "8754")
    monkeypatch.setattr(app.importlib.util, "find_spec", lambda name: None)
    monkeypatch.setattr(local_server, "serve", lambda port: port)
    assert app.main() == 8754
