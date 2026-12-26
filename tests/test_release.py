"""Public CLI contracts and portable release regressions."""

import io
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest
import yaml
from jsonschema import Draft4Validator, FormatChecker

from benchmarks import split_c
from speccone import __version__
from speccone.canonical import digest
from speccone.cli import main
from speccone.demo import VERSIONS, demo
from speccone.sarif import sarif
from speccone.web import local_server

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/fixtures/software_bridge"
SNAPSHOT = ROOT / "speccone/snapshots" / VERSIONS[0]
SCHEMA = Draft4Validator(
    json.loads((ROOT / "tests/schema/sarif-schema-2.1.0.json").read_bytes()),
    format_checker=FormatChecker(),
)


def test_metadata_and_demo(capsys):
    citation = yaml.safe_load((ROOT / "CITATION.cff").read_bytes())
    with pytest.raises(SystemExit) as exc:
        main(["--version"])
    assert exc.value.code == 0
    assert capsys.readouterr().out.strip() == citation["version"] == __version__ == "1.2.0"
    assert citation["license"] == "MIT"
    assert [a["family-names"] for a in citation["authors"]] == ["Peng", "Wu"]
    assert main(["demo"]) == 0
    text = capsys.readouterr().out
    assert all(name in text for name in VERSIONS)
    assert main(["demo", "--json"]) == 0
    assert json.loads(capsys.readouterr().out) == demo()


@pytest.mark.parametrize(
    "backend,folder,languages,count",
    [
        ("lean", SNAPSHOT, None, 2),
        ("auto", SNAPSHOT, None, 2),
        ("auto", FIXTURES, {"dafny": 8, "lean": 8, "verus": 8}, 12),
        ("software", FIXTURES, {"dafny": 8, "lean": 8, "verus": 8}, 12),
        ("dafny", FIXTURES, {"dafny": 8}, 4),
        ("verus", FIXTURES, {"verus": 8}, 4),
    ],
)
def test_public_reports(capsys, backend, folder, languages, count):
    def run(fmt):
        assert main(["scan", str(folder), "--backend", backend, "--format", fmt]) == 0
        output = capsys.readouterr().out
        assert str(ROOT) not in output
        return output if fmt == "html" else json.loads(output)

    report, ledger = run("json"), run("ledger")
    assert report["ledger"] == ledger and ledger["schema"] == "lsa.ledger/2.0"
    assert ledger["row_digest"] == digest(ledger["rows"])
    assert len(report["findings"]) == count
    if languages:
        assert report["summary"]["by_language"] == languages
        assert all("/drifted/" in f["file"] for f in report["findings"])
        assert not ledger["release_enabled"]
    else:
        assert "nextBound" in report["headlines"]
        assert ledger["rows"][0]["proof_closure_digest"]
    sarif = run("sarif")
    SCHEMA.validate(sarif)
    assert len(sarif["runs"][0]["results"]) == count
    assert sarif["runs"][0]["tool"]["driver"]["semanticVersion"] == __version__
    html = run("html")
    assert html.lower().startswith("<!doctype html>") and "default-src 'none'" in html


def test_lean_sarif_help_is_opt_in(monkeypatch, capsys):
    def scan():
        assert main(["scan", str(SNAPSHOT), "--format", "sarif"]) == 0
        document = json.loads(capsys.readouterr().out)
        SCHEMA.validate(document)
        return document

    monkeypatch.delenv("SPECCONE_HELP_BASE_URL", raising=False)
    offline = scan()
    rules = offline["runs"][0]["tool"]["driver"]["rules"]
    assert len(rules) == 8 and all("helpUri" not in rule for rule in rules)
    base = "https://docs.example.org/speccone/rules"
    monkeypatch.setenv("SPECCONE_HELP_BASE_URL", base)
    linked = scan()
    for rule in linked["runs"][0]["tool"]["driver"]["rules"]:
        assert rule.pop("helpUri") == base + "#" + rule["id"].split("/")[1].lower()
    assert linked == offline

    assert main(["scan", str(SNAPSHOT), "--format", "json"]) == 0
    report = json.loads(capsys.readouterr().out)
    for bad in (
        "",
        "file:///rules",
        "https://127.0.0.1/rules",
        "https://user@docs.example.org",
        base + "#s1",
    ):
        assert sarif(report, help_base_url=bad) == offline


def test_automatic_selection_filters_rust_decoys(capsys, tmp_path):
    def scan(*args):
        assert main(["scan", str(tmp_path), *args]) == 0
        return json.loads(capsys.readouterr().out)

    (tmp_path / "Main.lean").write_text("theorem real : True := by trivial")
    (tmp_path / "other.rs").write_text('fn f() { let _ = "verus!{}"; } // verus! { }')
    for folder in ("build", "target", "confidential", ".work"):
        (tmp_path / folder).mkdir()
        (tmp_path / folder / "Ignored.dfy").write_text("method Bad() { assume false; }")
    assert "real" in scan()["headlines"]
    (tmp_path / "test.rs").write_text("verus /* detail */ ! { proof fn t() { admit(); } }")
    assert scan()["summary"]["by_language"] == {"lean": 1, "verus": 1}
    assert "real" in scan("--backend", "lean")["headlines"]
    (tmp_path / "test.rs").unlink()
    (tmp_path / "Test.dfy").write_text("method T() { assume false; }")
    assert scan()["summary"]["by_language"] == {"lean": 1, "dafny": 1}


@pytest.mark.parametrize(
    "args",
    [
        ["--backend", "dafny", "--root", "T"],
        ["--backend", "auto", "--tex", "paper.tex"],
        ["--backend", "software", "--format", "md"],
        ["--backend", "verus", "--export", "proof.ndjson"],
    ],
)
def test_reject_unavailable_features(args):
    with pytest.raises(SystemExit) as exc:
        main(["scan", str(FIXTURES), *args])
    assert exc.value.code == 2


def test_backend_filters_and_source_boundaries(tmp_path, capsys):
    path = tmp_path / "one.dfy"
    path.write_text("method T() { assume false; }")
    assert main(["scan", str(path), "--backend", "auto"]) == 0
    assert json.loads(capsys.readouterr().out)["findings"][0]["rule"] == "DFY-T0"
    link = tmp_path / "alias.dfy"
    link.symlink_to(path)
    for candidate, backend in [(path, "verus"), (link, "dafny"), (link, "auto")]:
        with pytest.raises(SystemExit) as exc:
            main(["scan", str(candidate), "--backend", backend])
        assert exc.value.code == 2


def test_cli_rollout_io_and_signature(tmp_path, monkeypatch, capsys):
    args = ["rlvr-check", "--theorem", "t", "--signature", "True", "--base-reward", "0.75"]
    clean = "theorem t : True := True.intro"
    bad = "theorem t (h : True) : True := h"
    monkeypatch.setattr(sys, "stdin", io.StringIO(clean))
    assert main(args) == 0
    good = json.loads(capsys.readouterr().out)
    assert good["reward"] == 0.75 and not good["hard_reject"] and not good["codes"]
    file = tmp_path / "draft.lean"
    file.write_text(bad)
    for extra in ([str(file)], ["--code", bad, "--json"]):
        assert main(args + extra) == 0
        rejected = json.loads(capsys.readouterr().out)
        assert rejected["hard_reject"] and rejected["reward"] == 0
        assert "R1" in rejected["codes"] and rejected["signature_hash"] != good["signature_hash"]
    assert (
        main(["rlvr-check", "--code", "theorem t : False → False := id", "--mode", "shaping"]) == 0
    )
    assert json.loads(capsys.readouterr().out)["reward"] == 0.95
    with pytest.raises(SystemExit) as exc:
        main(["rlvr-check", "--code", clean + " " * 65536])
    assert exc.value.code == 2


def test_web_cli_offline_check_and_bind_controls(monkeypatch, capsys):
    def blocked(*args, **kwargs):
        pytest.fail("web check performed external I/O")

    for target in ("socket.socket", "socket.getaddrinfo", "subprocess.Popen"):
        monkeypatch.setattr(target, blocked)
    assert main(["web", "--check", "--host", "127.0.0.1", "--port", "7860"]) == 0
    result = json.loads(capsys.readouterr().out)
    assert result["status"] == "ok" and result["versions"] == list(VERSIONS)
    assert len(result["routes"]) == 8 and len(result["tabs"]) == 4
    with pytest.raises(ValueError, match="loopback"):
        local_server.make_server(host="0.0.0.0")
    for args in (["--host", "0.0.0.0"], ["--port", "65536"]):
        with pytest.raises(SystemExit) as exc:
            main(["web", "--check", *args])
        assert exc.value.code == 2


def test_standalone_space_without_installed_package(tmp_path):
    from shutil import copytree

    from hf_space import engine_bridge as standalone
    from speccone.web import engine_bridge as packaged

    assert standalone.run_builtin_showcase() == packaged.run_builtin_showcase()
    space = copytree(ROOT / "hf_space", tmp_path / "space")
    result = subprocess.check_output(
        [sys.executable, "-E", "-S", "local_server.py", "--check"], cwd=space, text=True
    )
    assert json.loads(result) == local_server.self_check()


def test_readonly_workflow_on_mixed_tree(tmp_path):
    plan = yaml.safe_load((ROOT / ".github/workflows/speccone-audit.yml").read_bytes())
    assert plan["permissions"] == {"contents": "read"}
    steps = plan["jobs"]["scan"]["steps"]
    assert all(
        re.fullmatch(r"actions/[\w-]+@[a-f0-9]{40}", s["uses"]) for s in steps if "uses" in s
    )
    assert steps[0]["with"]["ref"] == "${{ job.workflow_sha }}"
    assert all(step["with"]["persist-credentials"] is False for step in steps[:2])
    assert steps[-1]["uses"].startswith("actions/upload-artifact@")
    source = tmp_path / "subject"
    source.mkdir()
    (source / "speccone.py").write_text("raise RuntimeError('caller code executed')")
    (source / "Main.lean").write_text("theorem yes : True := trivial")
    (source / "Check.dfy").write_text("method M() { assume false; }")
    auditor = tmp_path / "auditor"
    auditor.mkdir()
    (auditor / "speccone").symlink_to(ROOT / "speccone")
    summary = tmp_path / "summary"
    env = dict(PATH=os.environ["PATH"], GITHUB_STEP_SUMMARY=str(summary), OMP_NUM_THREADS="1")
    subprocess.run(["bash", "-c", steps[2]["run"]], env=env, cwd=auditor, check=True)
    sarif = json.loads((tmp_path / steps[-1]["with"]["path"]).read_bytes())
    SCHEMA.validate(sarif)
    assert "error · 1" in summary.read_text()
    assert sarif["runs"][0]["results"][0]["ruleId"] == "DFY-T0"


@pytest.mark.parametrize("mode", ["generic", "source", "documents"])
def test_bundled_split_c_rows(mode, monkeypatch):
    monkeypatch.delenv("SPECCONE_SPLIT_C_ROOT", raising=False)
    saved = json.loads((ROOT / "benchmarks/split-c.json").read_bytes())[mode]
    actual = split_c.score(*split_c.inputs(), mode)
    for key in ("rows", "counts", "paired", "explicit_pairs"):
        assert actual[key] == saved[key]
