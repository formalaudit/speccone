"""Exercise the packaged pre-commit hook without installing a hook in this checkout."""

import json
import re
import shlex
import subprocess
import sys
from pathlib import Path
from unittest.mock import patch

import pytest
import yaml

from speccone import review_hook
from speccone.backends.software_bridge import unified_ledger
from speccone.checks import scan
from speccone.sarif import sarif

ROOT = Path(__file__).resolve().parents[1]


def test_pre_commit_contract():
    (hook,) = yaml.safe_load((ROOT / ".pre-commit-hooks.yaml").read_bytes())
    assert hook["id"] == "speccone-review" and hook["language"] == "python"
    assert shlex.split(hook["entry"]) == ["python", "-I", "-B", "-m", "speccone.review_hook"]
    assert hook["pass_filenames"] is False and hook["verbose"] is True
    match = re.compile(hook["files"]).search
    for path in ("T.lean", "dir/M.DFY", "lib.rs", "claim.tex", "speccone.json", "a/speccone.json"):
        assert match(path)
    for path in ("T.lean.tmp", "src/not-speccone.json", "README.md", "x.py"):
        assert not match(path)


def run_hook(report, capsys):
    with patch.object(subprocess, "run") as run:
        run.return_value = subprocess.CompletedProcess([], 0, json.dumps(report).encode())
        assert review_hook.main() == 0
    run.assert_called_once_with(
        [
            sys.executable,
            "-I",
            "-B",
            "-m",
            "speccone",
            "scan",
            ".",
            "--backend",
            "auto",
            "--format",
            "sarif",
        ],
        capture_output=True,
        check=True,
    )
    output = capsys.readouterr()
    assert not output.err
    return output.out.splitlines()


def test_clean_tree(tmp_path, capsys):
    (tmp_path / "Main.lean").write_text("theorem t : True := True.intro")
    assert run_hook(sarif(scan(tmp_path)), capsys) == ["SpecCone: 0 source signals. Review only."]


def test_lean_findings_remain_advisory(capsys):
    data = sarif(scan(ROOT / "speccone/snapshots/v1_smuggled_fail"))
    first, *lines = run_hook(data, capsys)
    assert first == "SpecCone: 2 source signals. Review only."
    signals = [json.loads(line) for line in lines]
    assert {rule for rule, _, _ in signals} == {"SpecCone/S1", "SpecCone/S2"}
    assert all(re.fullmatch(r".+\.lean:\d+", location) for _, location, _ in signals)


def test_mixed_project_caps_output_and_escapes_untrusted_text(capsys):
    data = unified_ledger.to_sarif(unified_ledger.scan(ROOT / "tests/fixtures/software_bridge"))
    results = data["runs"][0]["results"]
    assert len(results) == 12
    first_location = results[0]["locations"][0]["physicalLocation"]
    first_location["artifactLocation"]["uri"] = "src/\x1b[31m\n田.dfy"
    lines = run_hook(data, capsys)
    assert lines[0] == "SpecCone: 12 source signals. Review only."
    assert len(lines) == 8 and "speccone scan . --format sarif" in lines[-1]
    assert all(line.isascii() and "\x1b" not in line for line in lines)
    assert [json.loads(line)[0] for line in lines[1:7]] == [row["ruleId"] for row in results[:6]]
    assert json.loads(lines[1])[1] == "src/\x1b[31m\n田.dfy:" + str(
        first_location["region"]["startLine"]
    )


@pytest.mark.parametrize(
    "info",
    [
        {"properties": {"diagnostics": ["details"]}},
        {"invocations": [{"toolExecutionNotifications": [{"level": "warning"}]}]},
    ],
)
def test_coverage_gaps_visible_even_without_findings(info, capsys):
    lines = run_hook({"runs": [{"results": [], **info}]}, capsys)
    assert "diagnostics" in lines[-1] and "--format ledger" in lines[-1]


@pytest.mark.parametrize(
    "error",
    [
        OSError("local error"),
        subprocess.CalledProcessError(2, ["scan"], stderr=b"local error"),
        b"invalid report",
        b'{"runs": []}',
        b'{"runs": [{"results": [{}]}]}',
    ],
)
def test_incomplete_scans_fail_without_partial_output(error, capsys):
    with patch.object(subprocess, "run") as run:
        if isinstance(error, bytes):
            run.return_value = subprocess.CompletedProcess([], 0, error)
        else:
            run.side_effect = error
        assert review_hook.main() == 2
    output = capsys.readouterr()
    assert not output.out
    assert "could not scan" in output.err and "local error" not in output.err
