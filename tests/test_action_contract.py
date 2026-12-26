import json
import os
import subprocess
import sys
from pathlib import Path

import yaml


def test_readonly_checkout_action(tmp_path):
    action = Path(__file__).resolve().parents[1] / "ci/action"
    spec = yaml.safe_load((action / "action.yml").read_text())
    assert spec["runs"]["using"] == "composite"
    assert "${{" not in spec["runs"]["steps"][0]["run"]
    work = tmp_path / "checkout"
    work.mkdir()
    before = work / "baseline"
    before.mkdir()
    after = work / "head"
    after.mkdir()
    for directory in (before, after):
        (directory / "Main.lean").write_text("theorem old : True := sorry")
        (directory / "paper.tex").write_text(r"\begin{theorem}True.\end{theorem}")
    (after / "speccone.py").write_text("raise RuntimeError('untrusted module')")
    env = dict(
        os.environ,
        GITHUB_WORKSPACE=str(work),
        RUNNER_TEMP=str(tmp_path),
        GITHUB_OUTPUT=str(tmp_path / "outputs"),
        GITHUB_STEP_SUMMARY=str(tmp_path / "summary"),
        SC_PATH="head",
        SC_TEX="paper.tex",
        SC_BASELINE="baseline",
        SC_SARIF="true",
        PYTHONPATH=str(after),
    )

    def run():
        return subprocess.run(
            [sys.executable, "-I", "-B", str(action / "run.py")], env=env, cwd=after
        ).returncode

    assert run() == 0
    (after / "Main.lean").write_text("theorem old : True := sorry\ntheorem more : True := sorry")
    assert run() == 1
    path = (tmp_path / "outputs").read_text().splitlines()[-1].split("=", 1)[1]
    obj = json.loads(Path(path).read_text())
    assert obj["version"] == "2.1.0"
    assert [x["properties"]["declaration"] for x in obj["runs"][0]["results"]] == ["more"]
    env["SC_PATH"] = "../"
    assert run() == 2


def test_fast_findings_equal_ledger_rendering(tmp_path):
    from speccone.checks import scan
    from speccone.sarif import sarif

    (tmp_path / "Main.lean").write_text(
        "theorem t (n : Nat) : n = n := rfl\ntheorem q : True := sorry"
    )
    tex = tmp_path / "test.tex"
    tex.write_text(r"\begin{theorem} Some text.\end{theorem}")
    full = scan(tmp_path, tex=tex)
    fast = scan(tmp_path, tex=tex, findings_only=True)
    assert len(fast["headlines"]) == 2 and len(fast["coverage"]) == 1
    assert "ledger" not in fast and "ledger" in full and sarif(full) == sarif(fast)


def test_web_trap_stays_review():
    from speccone.web.engine_bridge import run_builtin_showcase

    obj = run_builtin_showcase()
    assert len(obj["versions"]) == 4
    assert all(v["ledger"]["rows"][0]["outcome"] == "REVIEW" for v in obj["versions"])
    assert "dead_constructor_unlinked" in obj["html"]
