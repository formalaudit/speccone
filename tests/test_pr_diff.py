"""PR-facing behavior, with executable controls for the reusable workflow."""

import json
import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest
import yaml

from speccone.cli import main
from speccone.demo import VERSIONS
from speccone.pr_diff import pr_diff, render

ROOT = Path(__file__).resolve().parents[1]
OPEN, FIX, SCOPE, TRAP = [ROOT / "speccone/snapshots" / v for v in VERSIONS]
CLEAN = "theorem ok : True := trivial\n"
BAD = "theorem bad : True := by sorry\n"


def tree(path, code, file="Main.lean"):
    path.mkdir()
    (path / file).write_text(code, encoding="utf-8")
    return path


def test_unchanged_legacy_signals_and_repair_are_silent():
    for base, head in [(OPEN, OPEN), (TRAP, TRAP), (OPEN, FIX), (TRAP, FIX)]:
        report = pr_diff(base, head)
        assert report["new_p0"] == report["total"] == report["omitted"] == 0
        assert not report["findings"] and "No new findings" in render(report)


def test_line_moves_and_comments(tmp_path):
    a = tree(tmp_path / "a", BAD)
    b = tree(tmp_path / "b", "\n-- moved\n" + BAD)
    assert not pr_diff(a, b)["total"]
    assert not pr_diff(b, a)["total"]


def test_new_head_only_trust_block_retains_location(tmp_path):
    base = tree(tmp_path / "old", BAD)
    head = tree(tmp_path / "new", "\n" + BAD + "theorem another : False := by admit\n")
    report = pr_diff(base, head)
    (item,) = report["findings"]
    assert item["root"] == item["dependency"] == "another"
    assert item["change"] == "trust_block" and item["priority"] == "P0"
    assert (item["file"], item["line"]) == ("Main.lean", 3)
    assert "missing or incomplete export" in item["unknown_reasons"]
    assert "Main.lean:3" in render(report)
    assert "bad" not in render(report)


def test_shared_dependency_changes_with_unchanged_theorem(tmp_path):
    root = "import Lib\ntheorem result : True := helper\n"
    a, b = [tree(tmp_path / k, root) for k in ("a", "b")]
    (a / "Lib.lean").write_text("theorem helper : True := trivial")
    (b / "Lib.lean").write_text("axiom helper : True")
    (item,) = pr_diff(a, b, targets=["result"])["findings"]
    assert (item["file"], item["line"], item["dependency"]) == ("Lib.lean", 1, "helper")
    assert item["root"] == "result" and item["change"] == "trust_block"
    assert not pr_diff(b, a)["total"]


def test_existing_block_does_not_hide_a_new_dependency(tmp_path):
    src = "axiom first : True\naxiom second : True\ntheorem t : True := "
    a = tree(tmp_path / "a", src + "first")
    b = tree(tmp_path / "b", src + "let _ := first; second")
    (item,) = pr_diff(a, b, targets=["t"])["findings"]
    assert item["dependency"] == "second" and item["priority"] == "P0"


def test_removing_the_last_caller_does_not_create_a_risk(tmp_path):
    src = "axiom first : True\ntheorem t : True := "
    a = tree(tmp_path / "a", src + "first")
    b = tree(tmp_path / "b", src + "trivial")
    assert not pr_diff(a, b)["findings"]
    assert pr_diff(b, a)["new_p0"] == 1


def test_target_outside_default_roots(tmp_path):
    a, b = [tree(tmp_path / k, "import Lib\n" + CLEAN) for k in ("a", "b")]
    (a / "Lib.lean").write_text(CLEAN.replace("ok", "hidden"))
    (b / "Lib.lean").write_text(BAD.replace("bad", "hidden") + BAD)
    (item,) = pr_diff(a, b, targets=["hidden"])["findings"]
    assert item["root"] == "hidden"
    assert not pr_diff(a, b, targets=["ok"])["findings"]
    with pytest.raises(ValueError, match="unknown theorem"):
        pr_diff(a, b, targets=["typo"])


def test_scope_does_not_rebroadcast_unresolved_input():
    (c,) = pr_diff(OPEN, SCOPE)["findings"]
    assert c["change"] == "disclosure_narrowed" and c["priority"] == "review"
    assert c["dependency"] == "StepBound" and c["claim"] == "successor bound"
    assert c["file"] == "Claim.md" and c["line"] == 1
    (regression,) = pr_diff(SCOPE, OPEN)["findings"]
    assert regression["change"] == "forwarded_input" and regression["priority"] == "P0"


def test_dead_producer_and_new_input_are_distinct():
    a = pr_diff(OPEN, TRAP)
    rows = {x["change"]: x for x in a["findings"]}
    assert set(rows) == {"dead_constructor_unlinked", "new_input"}
    assert rows["dead_constructor_unlinked"]["file"] == "Repair.lean"
    assert rows["new_input"]["dependency"] == "n ≤ n + 1"
    assert a["new_p0"] == 0


def test_raw_proof_change_is_not_a_risk(tmp_path):
    a, b = [
        tree(tmp_path / k, "theorem t : True := " + p)
        for k, p in [("a", "trivial"), ("b", "by exact trivial")]
    ]
    assert pr_diff(a, b)["total"] == 0


def test_instance_risk_does_not_repeat_for_a_moved_candidate(tmp_path):
    fixture = ROOT / "tests/fixtures/typeclasses"
    a, b = [shutil.copytree(fixture / "clean", tmp_path / k) for k in ("a", "b")]
    (b / "Proofs.lean").write_text("\n" + (b / "Proofs.lean").read_text())
    assert pr_diff(a, b)["total"] == 0
    shutil.copyfile(fixture / "variants/Projection.lean", b / "Proofs.lean")
    (risk,) = pr_diff(a, b)["findings"]
    assert risk["change"] == "instance_changed"
    assert "unresolved_prerequisite" in risk["unknown_reasons"]
    assert not pr_diff(b, a)["findings"]


def test_default_limit_and_opt_in_block_even_at_zero(tmp_path, capsys):
    a = tree(tmp_path / "a", CLEAN)
    b = tree(tmp_path / "b", CLEAN + "".join(BAD.replace("bad", f"t{i}") for i in range(5)))
    cmd = ["pr-diff", str(a), str(b)]
    assert main(cmd) == 0
    text = capsys.readouterr().out
    assert text.count("Main.lean:") == 3 and "2 more" in text
    assert main(cmd + ["--format", "json", "--max-findings", "0", "--fail-on-new-p0"]) == 1
    data = json.loads(capsys.readouterr().out)
    assert not data["findings"] and data["new_p0"] == data["omitted"] == 5
    assert main(cmd + ["--targets", "t1,t2", "t4", "--format", "json", "--max-findings", "2"]) == 0
    data = json.loads(capsys.readouterr().out)
    assert data["total"] == 3 and [x["root"] for x in data["findings"]] == ["t1", "t2"]
    assert main(cmd[:2] + [str(a), "--fail-on-new-p0"]) == 0
    assert main(["pr-diff", str(OPEN), str(SCOPE), "--fail-on-new-p0"]) == 0


@pytest.mark.parametrize(
    "opts", [["--max-findings", "-1"], ["--targets", " "], ["--format", "yaml"]]
)
def test_invalid_cli_input(opts):
    with pytest.raises(SystemExit) as failure:
        main(["pr-diff", str(OPEN), str(SCOPE), *opts])
    assert failure.value.code == 2


def test_markdown_safe_path_and_determinism(tmp_path, monkeypatch):
    monkeypatch.setenv("GITHUB_REPOSITORY", "team/project")
    monkeypatch.setenv("SPECCONE_HEAD_SHA", "a" * 40)
    a = tree(tmp_path / "a", CLEAN)
    b = tree(tmp_path / "b", BAD, "a ](x) `#.lean")
    text = render(pr_diff(a, b))
    assert text == render(pr_diff(a, b))
    assert "a%20%5D%28x%29%20%60%23.lean#L1" in text
    assert "github.com/team/project/blob/" + "a" * 40 in text
    assert text.count("`") % 2 == 0


def test_untrusted_companion_symlink(tmp_path):
    a, b = [tree(tmp_path / k, CLEAN) for k in ("a", "b")]
    (b / "speccone.json").symlink_to(a / "Main.lean")
    with pytest.raises(ValueError, match="escaped"):
        pr_diff(a, b)


def test_reusable_workflow_uses_only_the_auditor(tmp_path):
    workflow = yaml.safe_load((ROOT / ".github/workflows/speccone-pr-diff.yml").read_bytes())
    assert workflow["permissions"] == {"contents": "read"}
    assert workflow["on"]["workflow_call"]["inputs"]["fail-on-new-p0"]["default"] is False
    steps = workflow["jobs"]["review"]["steps"]
    assert all(re.fullmatch("actions/checkout@[a-f0-9]{40}", s["uses"]) for s in steps[:-1])
    assert all(s["with"]["persist-credentials"] is False for s in steps[:-1])
    assert [s["with"]["path"] for s in steps[:-1]] == ["auditor", "base", "head"]
    run = steps[-1]["run"]
    assert "$" + "{{" not in run and steps[-1]["working-directory"] == "auditor"
    auditor = tmp_path / "auditor"
    auditor.mkdir()
    (auditor / "speccone").symlink_to(ROOT / "speccone", target_is_directory=True)
    tree(tmp_path / "base", CLEAN)
    head = tree(tmp_path / "head", BAD)
    (head / "speccone.py").write_text("raise RuntimeError('untrusted import')")
    for gate in ("true", "false"):
        summary = tmp_path / (gate + ".md")
        env = dict(
            os.environ, GITHUB_STEP_SUMMARY=str(summary), LIMIT="3", GATE=gate, PYTHONPATH=str(head)
        )
        proc = subprocess.run(["bash", "-c", run], cwd=auditor, env=env)
        assert proc.returncode == int(gate == "true")
        assert "Main.lean:1" in summary.read_text()
