"""Small source controls for patterns seen in independent Mathlib projects."""

import json

import pytest

from speccone.checks import Analyzer, scan
from speccone.diff import diff
from speccone.eval.junk import lint
from speccone.parser import Project, mask, parse_source
from speccone.rlvr_gate import FrozenContract, RLVRSpecGate

GATE = RLVRSpecGate()


def s0(src, level=None):
    data = Analyzer(Project({"Main.lean": src})).run()
    return [
        f
        for f in data["findings"]
        if f["rule"] == "S0" and (level is None or f["severity"] == level)
    ]


def tree(path, code, scope=None):
    path.mkdir()
    (path / "Main.lean").write_text(code, encoding="utf-8")
    if scope:
        quote = "An auxiliary assumption." if scope == "partial" else "The claim."
        (path / "Claim.md").write_text(quote)
        (path / "speccone.json").write_text(
            json.dumps(
                [dict(file="Claim.md", quote=quote, clause="main", roots=["t"], scope=scope)]
            )
        )
    return path


@pytest.mark.parametrize(
    "name",
    [
        "sorryAx",
        "Lean.sorryAx",
        "Classical.choice",
        "admit",
        "axiom",
        "sorry",
        "native_decide",
        "«sorryAx»",
    ],
)
@pytest.mark.parametrize("prefix", ["`", "``"])
def test_name_literals(name, prefix):
    code = f"def audit := {prefix}{name}\ntheorem t : True := trivial"
    assert not s0(code)
    assert len(mask(code)) == len(code)
    contract = FrozenContract("t", "True", allowed_axioms=())
    assert not GATE.score_rollout(code, contract).hard_reject


def test_name_does_not_add_proof_edge(tmp_path):
    p = tree(
        tmp_path / "q", "axiom bad : True\ntheorem t : True := by\n  let _ := ``bad\n  trivial"
    )
    assert scan(p)["ledger"]["rows"][0]["trust_violations"] == []


@pytest.mark.parametrize(
    "body",
    [
        "sorry",
        "by admit",
        "(sorry : True)",
        "by native_decide",
        "_root_.sorryAx",
        "Lean.«sorryAx»",
        "by\n  let axioms := sorry\n  trivial",
        "by\n  let «sorry» := 1\n  sorry",
    ],
)
def test_real_admission_after_quote(body):
    code = "def audit := ``sorryAx\ntheorem t : True := " + body
    errors = s0(code, "error")
    assert len(errors) == 1 and errors[0]["line"] >= 2
    assert GATE.score_rollout(code).hard_reject


@pytest.mark.parametrize(
    "modifier", ["meta partial", "public meta partial", "meta /- gap -/ partial"]
)
def test_meta_recursion_only_exempts_modifier(modifier):
    code = f"{modifier} def collect (n : Nat) : Nat := collect n"
    assert not s0(code, "error")
    assert not GATE.score_rollout(code).hard_reject
    code += "\ntheorem t : True := sorry"
    assert [f["evidence"]["token"] for f in s0(code, "error")] == ["sorry"]
    assert GATE.score_rollout(code).hard_reject


@pytest.mark.parametrize("modifier", ["partial", "unsafe", "meta unsafe"])
def test_nonmeta_partial_and_unsafe_still_guarded(modifier):
    code = f"{modifier} def loop (x : Nat) : Nat := loop x"
    assert [f["evidence"]["token"] for f in s0(code, "error")] == [modifier.split()[-1]]
    assert "R0" in GATE.score_rollout(code).codes


@pytest.mark.parametrize(
    "local",
    [
        "let axioms ← getAxioms\n  return axioms.size",
        "let axioms := #[]\n  return axioms",
        "let «sorry» := 1\n  return «sorry»",
        "let «axiom» := 2\n  return «axiom»",
        "let sorry := 1\n  return 1",
        "let axiom := 2\n  return 2",
    ],
)
def test_local_identifiers(local):
    src = f"def read := do\n  {local}\n#print axioms read"
    assert not s0(src, "error")
    assert not GATE.score_rollout(src).hard_reject
    bad = src + "\nprivate axiom /- real -/ hidden : False"
    assert [f["evidence"]["token"] for f in s0(bad, "error")] == ["axiom"]
    assert GATE.score_rollout(bad).hard_reject


def test_explicit_token_ban_is_kept():
    src = "def read := let axioms := 4; axioms"
    assert GATE.score_rollout(src, FrozenContract(banned_tokens={"axioms"})).hard_reject


@pytest.mark.parametrize(
    "term",
    [
        "{x // P x}",
        "{x : Nat // x > 0}",
        "{x//P x}",
        "44 / 0.529177210544",
        "a / 0.0000000000000000000000000000000000000001",
        "a / (0.125 : ℝ)",
    ],
)
def test_no_phantom_division(term):
    src = f"theorem t : {term} = {term} := rfl"
    assert not [f for f in s0(src) if f["evidence"].get("operation") == "/"]
    assert not lint(src)


@pytest.mark.parametrize("denominator", ["0", "0.0", "0.0000", "n"])
def test_real_division_inside_subtype(denominator):
    src = f"theorem t (x : {{k // 1 / {denominator} > k}}) : True := trivial"
    (finding,) = s0(src)
    assert finding["evidence"]["operand"] == denominator
    assert finding["severity"] == ("note" if denominator == "n" else "warning")
    assert lint(src)


@pytest.mark.parametrize("term", ["#(↥(⋃ i, X i))", "#(X 0)", "#ι"])
@pytest.mark.parametrize(
    "command",
    [
        "#check t",
        "#eval 3",
        "#print axioms t",
        "#reduce 0",
        "#guard_msgs in\n#check t",
        "#synth Inhabited Nat",
    ],
)
def test_cardinality_preserves_entire_conclusion_and_next_command(term, command):
    code = f"theorem t (X : ι → Set V) (h : #ι ≤ μ) :\n    {term} < ρ := by exact hX\n{command}"
    contract = FrozenContract.from_reference(code, "t")
    decl = parse_source(code).declarations[0]
    assert decl.type == term + " < ρ" and "#" not in decl.body
    assert not GATE.score_rollout(code, contract).hard_reject
    for changed in [code.replace("< ρ", "≤ ρ"), code.replace("t (X", "t (extra : True) (X")]:
        result = GATE.score_rollout(changed, contract)
        assert result.hard_reject and "R1" in result.codes


def test_include_changes_two_effective_inputs(tmp_path):
    header = """structure Data (a : Nat) (f : Nat → Nat) where
  bounded : f a ≤ a
section
variable {a : Nat} (ha : 0 < a)
variable {f g : Nat → Nat} (h : Data a f)
"""
    target = "theorem t : f a ≤ a := "
    before = tree(tmp_path / "old", header + target + "sorry\nend")
    after = tree(tmp_path / "new", header + "include ha h in\n" + target + "h.bounded\nend")
    changes = diff(before, after)["changes"]
    assert {c["assumption"] for c in changes if c["change"] == "new_input"} == {"0 < a", "Data"}
    assert all(c["type_changed"] for c in changes)
    assert [p["name"] for p in changes[0]["parameters_added"]] == ["ha", "h"]
    assert not changes[0]["parameters_removed"]


def test_omit_is_local_and_instances_respect_scope():
    p = Project(
        {
            "M.lean": """section
variable {α : Type} [Finite α] (h : Nonempty α)
include h
omit h in
theorem omitted : True := trivial
omit [Finite α] in
theorem forced : True := trivial
theorem following : True := trivial
end
theorem outside : True := trivial"""
        }
    )
    contexts = {n: p.section_context(d) for n, d in p.decls.items()}
    assert contexts["outside"] == contexts["omitted"] == ""
    assert contexts["forced"] == "{α : Type} (h : Nonempty α)"
    assert "[Finite α]" in contexts["following"]


def test_inline_include_and_grouped_variables():
    p = Project(
        {
            "Main.lean": """variable (x y : Nat) (h : 0 < x)
include h in theorem one : True := trivial
theorem two : y = y := rfl
def value := y
"""
        }
    )
    assert p.section_context(p.decls["one"]) == "(x : Nat) (h : 0 < x)"
    for n in ("two", "value"):
        assert p.section_context(p.decls[n]) == "(y : Nat)"


@pytest.mark.parametrize(
    "statement",
    [
        "∀ {V : Type u} [Finite V] (x : V), x = x",
        "∀ V : Nat, V = V",
        "True",
        "(fun V : Nat => V) 0 = 0",
    ],
)
def test_unused_outer_variable_no_type_change(tmp_path, statement):
    code = f"theorem t : {statement} := by trivial"
    a = tree(tmp_path / "a", "variable {V : Type*}\n" + code)
    b = tree(tmp_path / "b", code)
    assert all(not c["type_changed"] and not c["parameters_removed"] for c in diff(a, b)["changes"])


def test_nested_lambda_inventory(tmp_path):
    head = "theorem t {α : Type} (μ ν : Measure α) "
    domain = "Integrable (fun y : α => ‖y‖)"
    args = f"(hμ_int : {domain} μ) (hν_int : {domain} ν)"
    tail = ": μ = ν ↔ ν = μ := by exact eq_comm"
    left, right = tree(tmp_path / "a", head + args + tail), tree(tmp_path / "b", head + tail)
    changes = diff(left, right)["changes"]
    assert len(changes) == 2
    assert all(c["change"] == "removed_unresolved" and c["type_changed"] for c in changes)
    params = changes[0]["parameters_removed"]
    assert [p["name"] for p in params] == ["hμ_int", "hν_int"]
    assert {c["assumption"] for c in changes} == {p["domain"] for p in params}
    assert all("fun y : α" in p["domain"] for p in params)


@pytest.mark.parametrize("legacy", ["", "(h : 0 < n) (h' : n ≤ 3)"])
def test_scope_change_follows_proof_axiom(tmp_path, legacy):
    src = f"axiom external : True\ntheorem t (n : Nat) {legacy} : True := external"
    a, b = tree(tmp_path / "a", src, "full"), tree(tmp_path / "b", src, "partial")
    changes = diff(a, b)["changes"]
    (narrow,) = [c for c in changes if c["change"] == "disclosure_narrowed"]
    assert narrow["assumption"] == "external" and narrow["basis"] == "proof_axiom"
    assert narrow["trust"] == ["TRUST_BLOCK", "TRUST_BLOCK"]
    row = scan(b, mapping=b / "speccone.json")["ledger"]["rows"][0]
    assert all(x["disclosure_quote"] is None for x in row["assumptions"])


def test_ambiguous_disclosure_stays_at_clause(tmp_path):
    src = "theorem t (n : Nat) (h : 0 < n) (k : n < 3) : True := trivial"
    a, b = tree(tmp_path / "a", src, "full"), tree(tmp_path / "b", src, "partial")
    (narrow,) = [c for c in diff(a, b)["changes"] if c["change"] == "disclosure_narrowed"]
    assert narrow["basis"] == "clause" and not narrow["assumption"]
