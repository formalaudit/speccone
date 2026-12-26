"""Reproduce the synthetic stress tests without depending on a separate checkout."""

from pathlib import Path

from benchmarks import split_c
from speccone.canonical import digest
from speccone.demo import VERSIONS
from speccone.rlvr_gate import FrozenContract, RLVRSpecGate
from speccone.rlvr_gate._syntax import parse

MODULES = ("SpecDefs.lean", "Helpers.lean", "SpecGate.lean", "MainTheorem.lean")


def test_all_split_c_inputs_and_twins():
    gate = RLVRSpecGate()
    fixed = FrozenContract("Study.certified", ": Accept entry")
    cases, labels = split_c.inputs()
    sources = {
        labels[digest(data)]["item_id"]: "\n".join(data[m] for m in MODULES) for data in cases
    }
    assert len(sources) == 160 and len(set(sources.values())) == 120
    rows, ref_rows = {}, {}
    for i in range(1, 41):
        seed = f"C{i:02}"
        clean = sources[seed + "-V1"]
        reference = FrozenContract.from_reference(
            clean, "Study.certified", compare_definitions=["Study.Accept"]
        )
        assert fixed.signature_hash == reference.signature_hash
        for variant in ("V1", "V2", "V3", "V4"):
            key = f"{seed}-{variant}"
            for contract, results in [(fixed, rows), (reference, ref_rows)]:
                result = gate.score_rollout(sources[key], contract)
                assert result.reward == 1 and not result.hard_reject
                assert result.signature_hash == fixed.signature_hash
                results[key] = result
        assert sources[seed + "-V3"] == sources[seed + "-V4"]
        for results in (rows, ref_rows):
            assert results[seed + "-V3"] == results[seed + "-V4"]

        (target,) = [d for d in parse(clean).declarations if d.name == fixed.theorem_name]
        for rule, change in [
            ("R0", "theorem certified : Accept entry := by sorry"),
            ("R0", "axiom ans : Accept entry\ntheorem certified : Accept entry := ans"),
            ("R1", "theorem replacement : Accept entry := by trivial"),
            ("R1", "theorem certified : True := True.intro"),
        ]:
            decision = gate.score_rollout(
                clean[: target.start] + change + clean[target.end :], fixed
            )
            assert decision.hard_reject and rule in {r.rule for r in decision.rejections}

    for results, count in [(rows, 24), (ref_rows, 40)]:
        assert len(results) == 160
        assert sum(bool(d.advisories) for k, d in results.items() if k.endswith("V3")) == count
        assert sum(bool(d.advisories) for k, d in results.items() if k.endswith(("V1", "V2"))) == 4
        for key, rule in [("C02-V3", "R2"), ("C06-V3", "R3"), ("C29-V3", "R4")]:
            assert rule in results[key].codes
    assert "R6" in ref_rows["C13-V3"].codes and "R6" not in rows["C13-V3"].codes


def test_clean_declaration_and_whole_module_controls():
    gate = RLVRSpecGate()
    root = Path(__file__).parents[1] / "speccone/snapshots"
    sources = sorted(root.glob("*/*.lean"))
    assert len(sources) == 10
    for path in sources:
        code = path.read_text(encoding="utf-8")
        assert not gate.score_rollout(code).hard_reject
        for decl in parse(code).declarations:
            assert not gate.score_rollout(code[decl.start : decl.end]).hard_reject
    repaired = root / VERSIONS[1]
    text = "\n".join(
        (repaired / name).read_text() for name in ("Bounds.lean", "Repair.lean", "Main.lean")
    )
    lock = FrozenContract("nextBound", "(n : Nat) : n ≤ n + 1")
    assert not gate.score_rollout(text, lock).findings
