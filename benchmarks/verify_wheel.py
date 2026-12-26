"""Verify the distribution and run the installed console script outside the checkout."""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WHEEL = ROOT / "dist/speccone-1.2.0-py3-none-any.whl"
VERSIONS = [
    "v1_smuggled_fail",
    "v2_repaired_pass",
    "v3_honest_conditional",
    "v4_dead_constructor_trap",
]
CHANGES = ["constructor_repair", "disclosure_narrowed", "dead_constructor_unlinked"]
SITES = {
    "dafny": {
        "auth/drifted/Check.dfy": ("DFY-T1", 3, 12),
        "consensus/drifted/Step.dfy": ("DFY-T0", 12, 8),
        "ledger/drifted/Transfer.dfy": ("DFY-T3", 3, 11),
        "sorting/drifted/Sort.dfy": ("DFY-T3", 10, 11),
    },
    "verus": {
        "auth/drifted/check.rs": ("VRS-T1", 7, 9),
        "consensus/drifted/step.rs": ("VRS-T0", 20, 9),
        "ledger/drifted/transfer.rs": ("VRS-T0", 4, 1),
        "sorting/drifted/sort.rs": ("VRS-T3", 13, 13),
    },
}


def smoke(runtime):
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        assert not base.resolve().is_relative_to(ROOT)
        env = dict(
            PATH="/usr/bin:/bin",
            HOME=tmp,
            TMPDIR=tmp,
            OMP_NUM_THREADS="1",
            PYTHONDONTWRITEBYTECODE="1",
            PYTHONHASHSEED="0",
            PIP_NO_INDEX="1",
            PIP_DISABLE_PIP_VERSION_CHECK="1",
            PIP_CONFIG_FILE=os.devnull,
            LANG="en_US.UTF-8",
        )

        def call(*args):
            return subprocess.check_output(args, cwd=base, env=env, text=True)

        venv = base / "install"
        call(runtime, "-I", "-m", "venv", "--without-pip", venv)
        python = venv / "bin/python"
        call(
            sys.executable,
            "-I",
            "-m",
            "pip",
            "--python",
            python,
            "install",
            "--no-index",
            "--no-deps",
            WHEEL,
        )
        cli = venv / "bin/speccone"
        version = call(cli, "--version").strip()
        assert version == "1.2.0"
        print(call(python, "--version").strip(), "speccone --version", version, flush=True)
        imports = call(
            python,
            "-I",
            "-c",
            """import importlib, pkgutil, sys, speccone
from pathlib import Path
from importlib.metadata import distributions
from speccone.demo import unpack
from speccone.native import available
from speccone.web.engine_bridge import run_builtin_showcase
assert Path(speccone.__file__).resolve().is_relative_to(Path(sys.prefix).resolve())
assert {d.name.lower() for d in distributions()} == {"speccone"}
modules = [m.name for m in pkgutil.walk_packages(speccone.__path__, "speccone.")
           if not m.name.endswith(".__main__")]
for module in modules:
    importlib.import_module(module)
assert not available()
assert len(run_builtin_showcase()["versions"]) == 4
unpack(".")
print(len(modules), "submodules imported, no third-party dependencies")""",
        )
        print(imports.strip())
        preview = call(cli, "demo")
        assert all(term in preview for term in VERSIONS + CHANGES)
        data = json.loads(call(cli, "demo", "--json"))
        assert list(data["snapshots"]) == VERSIONS
        assert all(s["rows"][0]["outcome"] == "REVIEW" for s in data["snapshots"].values())
        print(preview.strip())
        study = base / VERSIONS[0]
        for command in ("mcp", "prompt-pack", "pr-diff"):
            assert command in call(cli, command, "--help")
        packet = json.loads(call(cli, "prompt-pack", study, "--root", "nextBound"))
        pr = json.loads(call(cli, "pr-diff", study, base / VERSIONS[2], "--format", "json"))
        assert pr["total"] == 1 and pr["findings"][0]["change"] == "disclosure_narrowed"
        requests = [
            dict(
                jsonrpc="2.0",
                id=1,
                method="initialize",
                params=dict(
                    protocolVersion="2025-06-18",
                    capabilities={},
                    clientInfo=dict(name="smoke", version="1"),
                ),
            ),
            dict(jsonrpc="2.0", method="notifications/initialized"),
            dict(jsonrpc="2.0", id=2, method="tools/list"),
            dict(
                jsonrpc="2.0",
                id=3,
                method="tools/call",
                params=dict(
                    name="speccone_cone", arguments=dict(path=VERSIONS[0], root="nextBound")
                ),
            ),
        ]
        replies = subprocess.run(
            [cli, "mcp", "--workspace-root", base],
            cwd=base,
            env=env,
            input="".join(json.dumps(q) + "\n" for q in requests),
            text=True,
            capture_output=True,
            timeout=30,
            check=True,
        )
        assert not replies.stderr
        init, listing, result = map(json.loads, replies.stdout.splitlines())
        assert [init["id"], listing["id"], result["id"]] == [1, 2, 3]
        assert init["result"]["serverInfo"]["version"] == version
        tools = listing["result"]["tools"]
        assert len(tools) == 5 and all(t["annotations"]["readOnlyHint"] for t in tools)
        assert not result["result"]["isError"]
        assert result["result"]["structuredContent"] == packet
        print("MCP initialize, 5 read-only tools, cone equals prompt-pack, PR scope delta OK")
        for after, expected in zip(VERSIONS[1:], CHANGES, strict=True):
            delta = json.loads(call(cli, "diff", study, base / after, "--json"))
            changes = [x["change"] for x in delta["changes"]]
            assert changes[0] == expected
            if expected == CHANGES[-1]:
                assert "constructor_repair" not in changes and "new_input" in changes
                assert delta["changes"][0]["severity"] == "warning"
            print("diff", after, changes)

        reports = {}
        for fmt in ("json", "ledger", "md", "html", "sarif", "palomar", "formalization.yaml"):
            text = call(cli, "scan", study, "--mapping", study / "speccone.json", "--format", fmt)
            assert text.strip()
            if fmt in ("json", "ledger", "sarif", "palomar"):
                reports[fmt] = json.loads(text)
            elif fmt == "html":
                assert "<!doctype html>" in text.lower() and "nextBound" in text
        assert reports["json"]["ledger"] == reports["ledger"] == data["snapshots"][VERSIONS[0]]
        assert reports["ledger"]["schema"] == "lsa.ledger/2.0"
        hits = reports["sarif"]["runs"][0]["results"]
        assert reports["sarif"]["version"] == "2.1.0"
        rules = reports["sarif"]["runs"][0]["tool"]["driver"]["rules"]
        assert len(rules) == 8 and all("helpUri" not in rule for rule in rules)
        print("Lean SARIF: 8 rules, 0 default help URIs")
        assert {h["ruleId"] for h in hits} == {"SpecCone/S1", "SpecCone/S2"}
        print("scan", VERSIONS[0], "7 formats, lsa.ledger/2.0, SARIF 2.1.0, S1 and S2")

        # On macOS /tmp resolves through an OS alias. Neither nested link is a source.
        outside = base / "outside.lean"
        outside.write_text("theorem escaped : True := by sorry")
        (study / "escape.lean").symlink_to(outside)
        (study / "parent").symlink_to(base, target_is_directory=True)
        alias = json.loads(call(cli, "scan", study))
        real = json.loads(call(cli, "scan", study.resolve(), "--backend", "lean"))
        assert alias == real and alias["files"] == 2 and set(alias["headlines"]) == {"nextBound"}
        print(
            "temporary path alias", study != study.resolve(), "identical reports, 2 links ignored"
        )

        shutil.copytree(ROOT / "tests/fixtures/software_bridge", base / "fixtures")
        # Run the registered hook in a subject that could shadow an unisolated import.
        subject = base / "fixtures"
        (subject / "speccone.py").write_text("raise RuntimeError('unexpected import')")
        lines = subprocess.check_output(
            [python, "-I", "-B", "-m", "speccone.review_hook"], cwd=subject, env=env, text=True
        ).splitlines()
        assert lines[0] == "SpecCone: 12 source signals. Review only."
        assert len(lines) == 8 and "--format sarif" in lines[-1]
        assert all(len(json.loads(line)) == 3 for line in lines[1:-1])
        print("review hook: 12 signals, 6 locations, isolated imports")
        for backend, sites in SITES.items():
            args = (cli, "scan", "fixtures", "--backend", backend, "--format")
            ledger = json.loads(call(*args, "ledger"))
            assert ledger["schema"] == "lsa.ledger/2.0" and not ledger["diagnostics"]
            assert ledger["summary"]["by_language"] == {backend: 8}
            assert len(ledger["findings"]) == 4
            assert {
                f["file"]: (f["rule"], f["line"], f["column"]) for f in ledger["findings"]
            } == sites
            controls = [f for f in ledger["files"] if "/faithful/" in f["file"]]
            assert len(controls) == 4 and all(f["findings"] == 0 for f in controls)
            assert json.loads(call(*args, "json"))["ledger"] == ledger
            sarif = json.loads(call(*args, "sarif"))
            assert sarif["version"] == "2.1.0" and len(sarif["runs"][0]["results"]) == 4
            assert "<!doctype html>" in call(*args, "html").lower()
            print("scan", backend, "4/4 exact sites, 0/4 faithful flagged, 4 formats")
        mixed = json.loads(call(cli, "scan", "fixtures", "--backend", "auto", "--format", "ledger"))
        assert mixed["summary"]["findings"] == 12 and mixed["summary"]["files"] == 24
        assert (
            mixed["row_digest"]
            == "197d7e3836a7f2974fc01386b27bd7ae5c5dfeb57f7ef9001d9b57dceb534f3b"
        )
        print("scan auto", mixed["summary"])

        for code, reject in [
            ("theorem t : True := True.intro", False),
            ("theorem t (h : True) : True := h", True),
        ]:
            decision = json.loads(
                call(cli, "rlvr-check", "--theorem", "t", "--signature", "True", "--code", code)
            )
            assert decision["hard_reject"] is reject
            assert decision["reward"] == (0 if reject else 1)
            assert decision["codes"] == (["R1"] if reject else [])
            print("rlvr-check", {k: decision[k] for k in ("codes", "hard_reject", "reward")})
        web = json.loads(call(cli, "web", "--host", "127.0.0.1", "--check"))
        assert web["status"] == "ok" and web["versions"] == VERSIONS
        assert web["changes"] == CHANGES and len(web["routes"]) == 8 and len(web["tabs"]) == 4
        print("web --check", web["status"], "4 versions, 4 tabs, 8 routes")

        export = base / "example.ndjson"
        export.write_text(
            "\n".join(
                map(
                    json.dumps,
                    [
                        dict(meta=dict(format=dict(version="3.1.0"))),
                        {"in": 1, "str": {"str": "target", "pre": 0}},
                        dict(ie=0, sort=0),
                        dict(thm=dict(name=1, type=0, value=0)),
                    ],
                )
            )
        )
        flow = json.loads(call(cli, "trace", export, "target", "--explain-edges"))
        assert "native" not in flow and flow["proof_closure_digest"]
        print("Python trace fallback OK, wheel smoke passed", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("verification requires assertions")
    with zipfile.ZipFile(WHEEL) as archive:
        assert archive.testzip() is None
        files = {
            p.relative_to(ROOT).as_posix()
            for p in (ROOT / "speccone").rglob("*")
            if p.is_file() and p.suffix in {".py", ".md", ".cpp", ".css", ".js", ".lean", ".json"}
        }
        assert files == {name for name in archive.namelist() if name.startswith("speccone/")}
        for name in archive.namelist():
            assert not name.endswith((".pyc", ".so", ".dylib", ".exe"))
            if name.startswith("speccone/"):
                assert archive.read(name) == (ROOT / name).read_bytes()
            if name.endswith("/METADATA"):
                assert all(
                    "extra ==" in line
                    for line in archive.read(name).decode().splitlines()
                    if line.startswith("Requires-Dist:")
                )
    print(WHEEL.name, hashlib.sha256(WHEEL.read_bytes()).hexdigest(), flush=True)
    for runtime in sys.argv[1:] or [sys.executable]:
        smoke(runtime)
