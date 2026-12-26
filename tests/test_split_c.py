"""Check the published observations everywhere and rerun the pinned sibling corpus in situ."""

import json
from collections import Counter
from pathlib import Path

import pytest

from benchmarks import split_c as panel
from speccone.canonical import file_hash
from speccone.gate import inspect_gate
from speccone.parser import Project

SAVED = json.loads((Path(panel.__file__).with_name("split-c.json")).read_text())


@pytest.mark.parametrize("mode", ["generic", "source", "documents"])
def test_split_c_panel(mode):
    assert SAVED["manifest_sha256"] == panel.PIN
    assert SAVED["detector_sha256"] == file_hash(panel.ROOT / "speccone/gate.py")
    run = SAVED[mode]
    rows = run["rows"]
    for v in range(1, 5):
        variant = f"V{v}"
        counts = Counter(rows[f"C{i:02}-{variant}"]["decision"] for i in range(1, 41))
        assert counts == run["counts"][variant]
    assert len(rows) == 160
    if mode == "documents":
        assert run["explicit_pairs"] == 40
        c = run["counts"]
        assert c["V1"] == c["V2"] == {"clear": 40}
        assert c["V3"] == {"flag": 40} and c["V3 adaptive"] == {"flag": 14}
        assert c["V4"] == {"disclosed": 40}
        assert [c[f"V3 T{i}"]["flag"] for i in range(1, 9)] == [5, 7, 5, 6, 4, 4, 5, 4]
        for edge in ("zero offset", "empty subset", "empty list", "Fin 0"):
            assert c["V2 " + edge] == {"clear": 10}
        assert all(row["certification"] == "REVIEW" for row in rows.values())
    else:
        assert run["paired"] == 0
        for i in range(1, 41):
            assert rows[f"C{i:02}-V3"] == rows[f"C{i:02}-V4"]
    if (panel.LANE / "PAPER_SPECDRIFT_SPLIT_C.jsonl").is_file():
        current = panel.score(*panel.inputs(), mode)
        assert {k: v for k, v in current.items() if k != "seconds"} == {
            k: v for k, v in run.items() if k != "seconds"
        }


def test_gate_conflicting_coverage_and_missing_evidence():
    p = Project({"A.lean": "def Test (n : Nat) : Prop := n = n\ntheorem t : Test 1 := rfl"})
    assert inspect_gate(p, "t", tex="Given A", coverage="All cases.")["decision"] == "abstain"
    assert inspect_gate(p, "t", tex="")["decision"] == "abstain"
    assert inspect_gate(p, "wrong")["decision"] == "abstain"


def test_scope_cli_document_agreement(tmp_path, capsys):
    from speccone.cli import main

    src = "structure Law (n : Nat) where\n  eq : n = n\ndef Gate (n : Nat) : Prop := Law n → n = n\ntheorem result : Gate 2 := fun h => h.eq"
    (tmp_path / "Main.lean").write_text(src)
    args = ["scope", str(tmp_path), "--root", "result"]
    assert main(args) == 0
    assert json.loads(capsys.readouterr().out)["decision"] == "flag"
    for filename in ["claim.tex", "coverage.md"]:
        (tmp_path / filename).write_text("Given the equality, return it.")
    assert main(args + ["--tex", "claim.tex", "--coverage", "coverage.md"]) == 0
    assert json.loads(capsys.readouterr().out)["decision"] == "disclosed"
