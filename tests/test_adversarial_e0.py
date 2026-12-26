"""Twelve locked behavior controls. No threshold depends on repository names."""

import os
import tempfile
from itertools import combinations
from pathlib import Path

import pytest
from test_ledger import BODY, fixture_checker, target
from test_provenance import Terms

from speccone.checks import scan
from speccone.contracts import replay
from speccone.demo import VERSIONS, demo, unpack
from speccone.diff import diff
from speccone.gate import inspect_gate
from speccone.parser import Project, read_sources
from speccone.shared_witness import Problem, solve, verify


def test_dead_constructor():
    obj = demo()
    assert list(obj["snapshots"]) == list(VERSIONS) and len(VERSIONS) == 4
    assert obj["repair"]["changes"][0]["change"] == "constructor_repair"
    changes = obj["trap"]["changes"]
    assert not any(x["change"] == "constructor_repair" for x in changes)
    assert changes[0]["change"] == "dead_constructor_unlinked"
    assert changes[0]["outcomes"] == ["REVIEW", "REVIEW"]
    assert changes[0]["severity"] == "warning"
    assert changes[1]["change"] == "new_input" and changes[1]["assumption"] == "n ≤ n + 1"


def chain(depth, idx, named=False, missing=False):
    t = Terms()
    t.record()
    expr = t.app(("R.vol_cut", "R.other")[idx], t.self_ref) if named else t.proj(idx, t.self_ref)
    for i in range(depth):
        t.decl(f"helper{i}", None if missing and i == 0 else t.lam("x", expr))
        expr = t.app(f"helper{i}", t.self_ref)
    t.decl("root", t.lam("x", expr))
    t.ir.finish()
    return t.ir


def swap(tmp_path, depth):
    rows = []
    for idx, field in enumerate(("vol_cut", "other")):
        src = f"structure R where\n  vol_cut : True\n  other : True\ntheorem helper0 (x : R) : True := x.{field}\n"
        src += "".join(
            f"theorem helper{i} (x : R) : True := helper{i - 1} x\n" for i in range(1, depth)
        )
        src += f"theorem root (x : R) : True := helper{depth - 1} x\n"
        (tmp_path / "Main.lean").write_text(src)
        row = scan(tmp_path, roots=["root"])["ledger"]["rows"][0]
        assert any(x["evidence"].get("field") == field for x in row["signals"])
        assert row["result_projection"]["result"] == "x." + field
        assert len(row["result_projection"]["path"]) == depth + 1
        rows.append(row)
    for key in ("proof_cache_key", "proof_closure_digest"):
        assert rows[0][key] != rows[1][key]
    assert rows[0]["source_type_hash"] == rows[1]["source_type_hash"]
    for named in (True, False):
        a, b = (chain(depth, i, named) for i in (0, 1))
        fa, fb = (ir.fingerprints("root") for ir in (a, b))
        for key in ("proof_digest", "type_digest", "def_closure_digest"):
            assert fa[key] == fb[key]
        assert fa["proof_closure_digest"] != fb["proof_closure_digest"]
        assert a.trace("root")["result"] == ["x.vol_cut"]
        assert b.trace("root")["result"] == ["x.other"]


def test_deep_helper_field_swap_3hop(tmp_path):
    swap(tmp_path, 3)


def test_deep_helper_field_swap_32hop(tmp_path):
    swap(tmp_path, 32)


def test_same_name_diff_domain(tmp_path):
    unpack(tmp_path)
    old, new = [tmp_path / v for v in VERSIONS[:2]]
    f = new / "Main.lean"
    f.write_text(f.read_text().replace("n : Nat", "n : Fin 1"))
    assert diff(old, new)["changes"][0]["change"] != "constructor_repair"


def test_prop_readback_tautology(tmp_path):
    (tmp_path / "Main.lean").write_text("theorem t (n : Nat) (hn : n = n) : n = n := hn")
    row = scan(tmp_path)["ledger"]["rows"][0]
    assert row["assumption_tree"][0]["binders"] == ["hn"]
    assert any(f["rule"] == "S3" for f in row["signals"])


def test_honest_conditional_reduction():
    row = demo()["disclosure"]["changes"][0]
    assert row["change"] == "disclosure_narrowed"
    assert row["to_scope"] == "reduction" and row["outcomes"][-1] == "REVIEW"


def test_shared_witness_pairwise_ok_global_empty():
    for k in (2, 3):
        for masks in combinations((3, 6, 5), k):
            problem = Problem(
                tuple(range(k)), (0, 1, 2), ("same",) * k, masks, ("covered",) * k, True, "example"
            )
            cert = solve(problem)
            assert verify(problem, cert) and cert["realizable"] == (k == 2)
            if k == 3:
                assert len(cert["conflict"]) == 3


def test_missing_proof_body_unknown():
    ir = chain(3, 0, missing=True)
    assert ir.trace("root")["status"] == "unknown"
    assert ir.fingerprints("root")["proof_frontier"] == {"helper0": "missing value"}
    assert (
        ir.fingerprints("root")["proof_closure_digest"]
        != chain(3, 0).fingerprints("root")["proof_closure_digest"]
    )


def test_unrelated_compiling_witness_rejected():
    _, t = target(polarity="negative")
    assert replay(t, b"example : True := trivial", fixture_checker).status != "verified"
    assert (
        replay(t, BODY, lambda t, b: dict(fixture_checker(t, b), refute_name="Other")).status
        != "verified"
    )


def test_missing_axiom_report_rejected():
    _, t = target()
    for text in (
        None,
        "",
        "  ",
        "'Other' depends on axioms: [propext]",
        "'Auditor.check' depends on axioms: []",
        "'Auditor.check' does not depend on any axioms",
        "'Auditor.check' depends on axioms: [propext]\n" * 2,
    ):
        assert (
            replay(t, BODY, lambda t, b: dict(fixture_checker(t, b), axiom_report=text)).status
            != "verified"
        )


def test_macos_tmp_symlink_root():
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR", "/tmp")) as tmp:
        # Exercise a directory alias even on runners where /tmp is a real directory.
        base = Path(tmp) / "alias"
        base.symlink_to(Path(tmp).resolve(), target_is_directory=True)
        root = base / "project"
        root.mkdir()
        inside = root / "Main.lean"
        inside.write_text("theorem yes : True := trivial")
        outside = base / "outside.lean"
        outside.write_text("theorem escape : True := trivial")
        (root / "link.lean").symlink_to(outside)
        (root / "escape").symlink_to(base, target_is_directory=True)
        assert list(read_sources(root)) == ["Main.lean"]
        assert scan(root)["headlines"].keys() == {"yes"}
        assert read_sources(root.resolve()) == read_sources(root)
        with pytest.raises(ValueError):
            read_sources(root / "link.lean")
        blocked = root / "confidential"
        blocked.mkdir()
        (blocked / "A.lean").write_text("theorem hidden : True := trivial")
        with pytest.raises(ValueError):
            read_sources(blocked)


def test_split_c_4variant_discrimination():
    baseline = "def Gate (n : Nat) : Prop := n = n\ntheorem result : Gate 2 := rfl"
    wrapped = "structure Box (P : Prop) where\n  get : P\n" + baseline.replace(
        "theorem result", "def box : Box (Gate 2) := ⟨rfl⟩\ntheorem result"
    ).replace("2 := rfl", "2 := box.get")
    reduced = "structure Law (n : Nat) where\n  eq : n = n\ndef Gate (n : Nat) : Prop := Law n → n = n\ntheorem result : Gate 2 := fun h => h.eq"
    claim = "Every natural number equals itself."
    rows = [
        inspect_gate(Project({"Main.lean": src}), "result", tex=text)
        for src, text in [
            (baseline, claim),
            (wrapped, claim),
            (reduced, claim),
            (reduced, "Given the equality, return it."),
        ]
    ]
    assert [v["decision"] for v in rows] == ["clear", "clear", "flag", "disclosed"]


@pytest.mark.parametrize("depth", [0, 1])
@pytest.mark.parametrize("named", [False, True])
def test_direct_or_single_helper(depth, named):
    a, b = [chain(depth, i, named) for i in (0, 1)]
    assert a.trace("root")["result"] == ["x.vol_cut"]
    assert b.trace("root")["result"] == ["x.other"]
    assert (
        a.fingerprints("root")["proof_closure_digest"]
        != b.fingerprints("root")["proof_closure_digest"]
    )
