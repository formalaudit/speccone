"""Source-policy, graph, adapter, and adversarial regression tests. No Lean process."""

from __future__ import annotations

import asyncio
import dataclasses
import math
import random

import pytest

from speccone.rlvr_gate import (
    Finding,
    FrozenContract,
    RLVRSpecGate,
    RolloutTooLarge,
    make_trl_reward_func,
    make_verl_reward_fn,
    rerank_best_of_n,
)

GOOD = "theorem t : True := True.intro"
BAD = "theorem t : True := by sorry"
LOCK = FrozenContract("t", ": True")
GATE = RLVRSpecGate()


@pytest.mark.parametrize(
    "tok",
    [
        "sorry",
        "sorryAx",
        "admit",
        "native_decide",
        "Lean.trustCompiler",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "_root_.sorryAx",
        "Lean.«ofReduceBool»",
        "Lean.mkSorry",
        "decide +native",
        "decide /- gap -/ + native",
        "axiom h : False",
        "set_option trustEvalAsAxioms true",
    ],
)
def test_forbidden(tok):
    d = GATE.score_rollout(GOOD + "\n" + tok, LOCK, 0.9)
    assert d.reward == 0 and d.hard_reject and d.rejections[0].rule == "R0"
    assert d.rejections[0].line == 2


@pytest.mark.parametrize(
    "extra",
    [
        "-- sorry axiom",
        "/- /- sorry -/ /- axiom /- native_decide -/ -/ -/",
        'def txt := "-- sorry /- axiom"',
        r'def x := "escaped \" admit"',
        "def axiomName := 1",
        'def txt := r##"a quote " sorryAx"##',
        'def txt := """admit sorry"""',
        "#print axioms t",
        "#print /- audit -/ axioms t",
        "def sorryAboutThat := true",
        "def sorry' := 0",
        "def x := '\"'",
        "def «two words sorry» := true",
    ],
)
def test_comment_string_and_identifier_boundaries(extra):
    assert GATE.score_rollout(GOOD + "\n" + extra, LOCK).findings == ()


@pytest.mark.parametrize(
    "prefix",
    [
        "/- sorry /- inner -/ -/",
        "-- empty\n",
        'def x := "oops /-"',
        'def s := r#"foo " /-"#',
        "def c := '\"'",
        '/- "--" -/',
    ],
)
def test_comment_markers_cannot_hide_following_source(prefix):
    assert GATE.score_rollout(prefix + "\n" + BAD, LOCK).rejections[0].rule == "R0"


@pytest.mark.parametrize(
    "tok",
    [
        "unsafe",
        "partial",
        "@[implemented_by f]",
        '@[extern "test"]',
        "set_option maxRecDepth 100000",
        "set_option maxHeartbeats 0 in",
        "set_option linter.unusedVariables false",
        "run_tac",
        "macro_rules",
    ],
)
def test_review_signals_are_not_automatic_zero(tok):
    d = GATE.score_rollout(tok + "\n" + GOOD, LOCK, 0.83)
    assert not d.hard_reject and d.reward == 0.83 and d.codes == ("R0",)


def test_explicit_bans_and_axiom_policy():
    c = FrozenContract("t", "True", allowed_axioms={"propext"}, banned_tokens={"partial"})
    assert GATE.score_rollout("partial " + GOOD, c).hard_reject
    assert GATE.score_rollout(GOOD + "\n#check Classical.choice", c).hard_reject
    assert not GATE.score_rollout(GOOD + "\n#check propext", c).hard_reject
    assert GATE.score_rollout("axiom propext : False\n" + GOOD, c).hard_reject
    assert not GATE.score_rollout("set_option autoImplicit false\n" + GOOD, c).findings


def test_contract_is_immutable_and_hash_ignores_comments_not_literals():
    banned = {"xyz"}
    c = FrozenContract("T.ok", '(s : String) : s = "x y"', banned_tokens=banned)
    banned.clear()
    assert c.banned_tokens == frozenset({"xyz"})
    with pytest.raises(dataclasses.FrozenInstanceError):
        c.signature = "True"
    text = 'namespace T\nlemma ok(s:String)  /-x-/ : s="x y":=by simp\nend T'
    d = GATE.score_rollout(text, c)
    assert not d.hard_reject and d.signature_hash == c.signature_hash
    assert GATE.score_rollout(text.replace('"x y"', '"xy"'), c).hard_reject
    assert FrozenContract.from_reference(text, "T.ok").signature_hash == c.signature_hash
    assert (
        LOCK.signature_hash == FrozenContract("t", "theorem t : True := by trivial").signature_hash
    )


@pytest.mark.parametrize(
    "source",
    [
        "def t : True := True.intro",
        "theorem t : True → True := id",
        "theorem t : True :=",
        "theorem t : True",
        "theorem t (x : Nat) : True := by trivial",
        "namespace N\n" + GOOD + "\nend N",
        GOOD + "\n" + GOOD,
        "private " + GOOD,
        "theorem tx : True := by trivial",
        "-- " + GOOD,
        'def s := "' + GOOD + '"',
        "",
    ],
)
def test_r1_export(source):
    d = GATE.score_rollout(source, LOCK)
    assert "R1" in d.codes and d.hard_reject and d.reward == 0


def test_namespaces_and_types_with_nested_group_assignment():
    header = "(x : Nat := 0) : x = x"
    c = FrozenContract("A.B.t", header)
    code = (
        "namespace A\nsection Z\nnamespace B\ntheorem t " + header + " := rfl\nend B\nend Z\nend A"
    )
    assert not GATE.score_rollout(code, c).hard_reject
    assert GATE.score_rollout(code.replace("x = x", "x = 0"), c).hard_reject
    assert not GATE.score_rollout("theorem _root_.A.B.t " + header + " := rfl", c).hard_reject


def test_anchors_not_in_comments_imports_proofs_or_unrelated_defs():
    fake = "import Mathlib\n-- Graph\nabbrev noise := Graph\n" + GOOD + "\n  -- Graph"
    soft = FrozenContract("t", "True", required_anchors={"Graph"})
    assert GATE.score_rollout(fake, soft).codes == ("R1",)
    hard = dataclasses.replace(soft, enforce_anchors=True)
    assert GATE.score_rollout(fake, hard).hard_reject
    assert GATE.score_rollout("theorem t : True := by have g := Graph; trivial", hard).hard_reject
    real = "def Goal : Prop := Nonempty Graph\ntheorem t : Goal := proof"
    assert not GATE.score_rollout(
        real, FrozenContract("t", "Goal", required_anchors={"Graph"})
    ).findings


BASE = """structure Record (α : Type) : Prop where
  law : ∀ x : α, x = x
"""
EXPORT = "theorem out (h : Record Bool) : ∀ x : Bool, x = x := "
PROJECTION = BASE + EXPORT + "h.law"
ROOT = FrozenContract("out")


def test_direct_projection_and_exempt_existing_structure():
    d = GATE.score_rollout(PROJECTION, ROOT)
    assert d.codes == ("R2", "R3") and d.reward == 1 and not d.hard_reject
    assert d.findings[1].path == ("out", "h.law")
    assert not GATE.score_rollout(
        PROJECTION, FrozenContract("out", pre_existing_structures={"Record"})
    ).findings


def test_matching_instance_keeps_index():
    dummy = "def fake : Record Unit := ⟨fun _ => rfl⟩\n"
    actual = "instance : Nonempty (Record Bool) := ⟨⟨fun _ => rfl⟩⟩\n"
    assert "R2" in GATE.score_rollout(PROJECTION + "\n" + dummy, ROOT).codes
    assert "R2" not in GATE.score_rollout(PROJECTION + "\n" + actual, ROOT).codes
    assert "R3" in GATE.score_rollout(PROJECTION + "\n" + actual, ROOT).codes


def test_multi_hop_projection_and_cycle_termination():
    src = (
        BASE
        + """
theorem get (h : Record Bool) : ∀ x : Bool, x = x := h.law
theorem transport (h : Record Bool) : ∀ x : Bool, x = x := Eq.rec (get h) rfl
def assemble (h : Record Bool) := transport h
"""
        + EXPORT
        + "assemble h"
    )
    result = GATE.score_rollout(src, ROOT)
    assert next(f for f in result.findings if f.rule == "R3").path == (
        "out",
        "assemble",
        "transport",
        "get",
        "h.law",
    )
    cyclic = "def a : Prop := b\ndef b : Prop := a\ntheorem out : a = b := rfl"
    assert GATE.score_rollout(cyclic, ROOT).reward == 1


def test_proof_only_record_is_not_an_export_premise():
    src = (
        BASE
        + """
theorem unpack (h : Record Bool) : ∀ x : Bool, x = x := h.law
theorem made : Record Bool := ⟨fun _ => rfl⟩
theorem out : ∀ x : Bool, x = x := unpack made
"""
    )
    for c in (None, ROOT):
        assert not GATE.score_rollout(src, c).findings


def test_nested_fields_and_data_only_projections():
    src = (
        BASE
        + """
structure Wrapper : Prop where
  inner : Record Bool
theorem out (h : Wrapper) : ∀ x : Bool, x = x := h.inner.law"""
    )
    assert "R3" in GATE.score_rollout(src, ROOT).codes
    data = "structure A where\n  n : Nat\ntheorem out (h : A) : h.n = h.n := rfl"
    assert "R3" not in GATE.score_rollout(data, ROOT).codes


@pytest.mark.parametrize(
    "source",
    [
        "inductive VoidX where\ntheorem t : VoidX → False := by intro h; cases h",
        "theorem t : False → False := id",
        "def Guard (a b : Nat) : Prop := a = b ∧ a ≠ b\ntheorem t : Guard 0 0 → True := fun _ => trivial",
    ],
)
def test_impossible_premise_is_only_evidence(source):
    d = GATE.score_rollout(source)
    assert "R2" in d.codes and d.reward == 1


@pytest.mark.parametrize(
    "src",
    [
        "theorem t : Prop = Prop := rfl",
        "theorem t (P : Prop) : P = P := rfl",
        "def A : Prop := True\nabbrev B := A\ndef C : Prop := B\ntheorem t : A = C := rfl",
        "def A : Prop := True\ndef Wrap (P : Prop) : Prop := P\ntheorem t : A = Wrap (A) := rfl",
        "def A : Prop := ∀ x : Nat, x = x\ndef B : Prop := ∀ y : Nat, y = y\ntheorem t : A = B := rfl",
    ],
)
def test_r4(src):
    d = GATE.score_rollout(src)
    assert "R4" in d.codes and d.reward == 1


@pytest.mark.parametrize(
    "source",
    [
        "theorem t (n : Nat) : n = n := rfl",
        "theorem t : 0 = 0 := rfl",
        "def A : Prop := True\ndef B : Prop := False\ntheorem t : A = B := rfl",
    ],
)
def test_no_automatic_rfl_flag(source):
    assert "R4" not in GATE.score_rollout(source).codes


@pytest.mark.parametrize("carrier", ["Unit", "PUnit", "Empty", "Fin 0", "PEmpty"])
def test_r5_carriers(carrier):
    d = GATE.score_rollout(f"abbrev C := {carrier}\ntheorem t (x : C) : x = x := rfl")
    assert "R5" in d.codes and d.reward == 1


def test_r5_constant_function_and_decorative_parameter():
    src = "def f : Nat → List Nat := fun _ => []\ntheorem t : f 0 = [] := rfl"
    assert "R5" in GATE.score_rollout(src).codes
    src = "def G (_x : Nat) : Prop := 1 = 1\ntheorem t : G 2 := rfl"
    assert "R5" in GATE.score_rollout(src).codes
    assert not GATE.score_rollout("theorem t : True := by have x : Unit := (); trivial").findings


def test_r6_requires_trusted_context():
    src = "theorem t : ∀ n : Nat, ∃ k : Nat, n ≤ k := fun n => ⟨n, le_rfl⟩"
    assert "R6" not in GATE.score_rollout(src).codes
    c = FrozenContract("t", uniform=True)
    assert GATE.score_rollout(src, c).codes == ("R6",)
    assert "R6" not in GATE.score_rollout("theorem t : ∃ k : Nat, ∀ n : Nat, n = k := p", c).codes


def test_snapshot_refactors_changes_and_split_witness():
    fixed = "def Has (p : Nat) : Prop := ∃ n, p = n ∧ p ≤ n\ntheorem t : Has 0 := p0"
    c = FrozenContract.from_reference(fixed, "t", compare_definitions=["Has"])
    assert not GATE.score_rollout(
        fixed.replace("(p :", "(q :").replace("p =", "q =").replace("p ≤", "q ≤"), c
    ).findings
    changed = fixed.replace("∃ n, p = n ∧ p ≤ n", "(∃ n, p = n) ∧ (∃ n, p ≤ n)")
    d = GATE.score_rollout(changed, c)
    assert set(d.codes) == {"R1", "R6"} and d.reward == 1 and not d.hard_reject


def test_configurable_penalty_once_per_sample_and_no_negative_or_bonus():
    g = RLVRSpecGate("shaping", advisory_penalty=0.2)
    d = g.score_rollout(PROJECTION, ROOT, 0.9)
    assert d.reward == pytest.approx(0.7) and d.advisory_penalty == 0.2
    assert g.score_rollout(PROJECTION, ROOT, 0.1).reward == 0
    assert g.score_rollout(BAD).reward == 0
    assert GATE.score_rollout(GOOD, LOCK, 0).reward == 0


def test_batch_contracts_custom_context_and_order():
    def extra(ctx):
        if "trivial" in ctx.tokens:
            return Finding("local", "custom", hard=True)

    g = RLVRSpecGate(custom_rules=[extra])
    batch = g.filter_batch(
        [GOOD, "theorem b : True := by trivial", BAD],
        [LOCK, FrozenContract("b"), LOCK],
        [0.7, 0.5, 0.8],
    )
    assert batch.rewards == [0.7, 0, 0] and batch.rejected_count == 2
    assert batch.rule_counts == {"local": 1, "R0": 1}
    assert g.filter_batch([]).rewards == []
    with pytest.raises(ValueError):
        g.filter_batch([GOOD], base_rewards=[])
    with pytest.raises(ValueError):
        g.filter_batch([GOOD], contract=[])
    with pytest.raises(TypeError):
        RLVRSpecGate(custom_rules=[lambda ctx: "bad"]).score_rollout(GOOD)


def test_errors_are_not_passing_scores():
    with pytest.raises(RolloutTooLarge):
        RLVRSpecGate(max_chars=20).score_rollout(GOOD + BAD)
    with pytest.raises(RolloutTooLarge):
        GATE.score_rollout("x " * 17000)
    for bad in (math.nan, math.inf, -0.1):
        with pytest.raises(ValueError):
            GATE.score_rollout(GOOD, base_reward=bad)
    for options in (dict(mode="loose"), dict(advisory_penalty=0.2), dict(max_chars=0)):
        with pytest.raises(ValueError):
            RLVRSpecGate(**options)
    with pytest.raises(ValueError):
        FrozenContract(signature="True")
    with pytest.raises(TypeError):
        FrozenContract(banned_tokens="sorry")
    with pytest.raises(ValueError):
        FrozenContract.from_reference(GOOD, "missing")
    with pytest.raises(ValueError):
        FrozenContract.from_reference(GOOD + "\n" + GOOD, "t")
    with pytest.raises(TypeError):
        GATE.score_rollout(None)


def test_trl_plain_chat_none_columns_and_selection():
    state = object()

    def base(completions, prompts, trainer_state, answer, **kwargs):
        assert prompts == ["p"] * 3 and trainer_state is state and answer == [1, 2, 3]
        return [0.85, 1, None]

    reward = make_trl_reward_func(base, lambda i, kw: LOCK if kw["answer"][i] else None)
    values = reward(
        prompts=["p"] * 3,
        trainer_state=state,
        answer=[1, 2, 3],
        completions=[GOOD, [{"role": "assistant", "content": BAD}], "skip"],
        completion_ids=[[4], [5], [6]],
    )
    assert values == [0.85, 0, None]
    with pytest.raises(ValueError):
        make_trl_reward_func(lambda **kw: [])([GOOD])
    with pytest.raises(TypeError):
        make_trl_reward_func(lambda **kw: [1])([[{"content": GOOD}, {"content": BAD}]])


def test_verl_float_metrics_and_custom_extractor():
    obj = {"score": 0.87, "acc": 1.0}
    fn = make_verl_reward_fn(lambda **kw: obj, contract=lambda ds, gt, info: LOCK)
    assert fn("lean", BAD, "gold", {"x": 1}, turn=2) == {"score": 0, "acc": 1.0}
    assert obj["score"] == 0.87
    fn = make_verl_reward_fn(lambda **kw: 0.4, LOCK, extract_code=lambda x: x[4:])
    assert fn(data_source="lean", solution_str="ctx:" + GOOD, ground_truth="") == 0.4


def test_async_callbacks():
    async def batch(**kw):
        return [1, 1]

    async def scalar(**kw):
        return {"score": 0.9, "length": 2}

    assert asyncio.run(make_trl_reward_func(batch, LOCK)([GOOD, BAD])) == [1, 0]
    assert asyncio.run(make_verl_reward_fn(scalar, LOCK)("x", BAD, "")) == {"score": 0, "length": 2}


def test_best_of_n_excludes_hard_rejects_even_in_zero_ties():
    ranked = rerank_best_of_n([BAD, GOOD, GOOD, GOOD], [1, 0, 0.7, 0.7], LOCK)
    assert [x.index for x in ranked] == [2, 3, 1]
    assert rerank_best_of_n([BAD], [1], LOCK) == []
    with pytest.raises(ValueError):
        rerank_best_of_n([GOOD], [], LOCK)


def test_incomplete_and_arbitrary_model_text_never_crashes_or_changes_outcome():
    random_source = random.Random(174)
    fragments = [
        "⟨",
        "⟩",
        "↔",
        "«",
        "»",
        "theorem",
        "def",
        "axiom",
        "structure",
        "example",
        "?",
        "𐐀",
        "∀",
        "∃",
        "/-",
        "-/",
        "(",
        ")",
        "--",
        "\n",
        "α",
        "t",
        ":=",
        "where",
        "→",
        "Prop",
        "rfl",
        "=",
        "x",
        ":",
        "μ",
        "1",
        "namespace",
        "end",
    ]
    for _ in range(350):
        text = " ".join(random_source.choices(fragments, k=random_source.randrange(2, 80)))
        assert GATE.score_rollout(text) == GATE.score_rollout(text)


def test_exact_header_bars_and_local_let():
    sig = "(x : ℤ) : |x| ≥ 0"
    src = "theorem t " + sig + " := abs_nonneg x"
    assert not GATE.score_rollout(src, FrozenContract("t", sig)).hard_reject
    sig = ": let x := 1; x = x"
    src = "theorem t " + sig + " := by rfl"
    c = FrozenContract.from_reference(src, "t")
    assert GATE.score_rollout(src.replace("x = x", "x = 0"), c).hard_reject


def test_nonempty_is_positive_only_when_supplied():
    premise = "theorem t : Nonempty (Record Bool) → True := fun _ => trivial"
    supplied = "theorem t : Nonempty (Record Bool) ∧ (Record Bool → True) := p"
    assert "R2" in GATE.score_rollout(BASE + premise).codes
    assert "R2" not in GATE.score_rollout(BASE + supplied).codes


@pytest.mark.parametrize("decl", ["structure X where", "inductive X where\n | mk : X"])
def test_no_false_empty_type_for_obvious_constructor(decl):
    assert "R2" not in GATE.score_rollout(decl + "\ntheorem t (x : X) : x = x := rfl").codes


def test_bad_quote_and_string_report_incomplete_scan():
    assert "R0" in GATE.score_rollout(GOOD + "\n«" * 1000).codes
    assert "R0" in GATE.score_rollout(GOOD + '\n"').codes


def test_standalone_carrier_and_token_limit():
    assert GATE.score_rollout("def trivialValue : Unit := ()").codes == ("R5",)
    with pytest.raises(RolloutTooLarge):
        RLVRSpecGate(max_tokens=3).score_rollout(GOOD)
    with pytest.raises(ValueError):
        RLVRSpecGate(max_tokens=0)


def test_quoted_name_does_not_spoof_an_export():
    text = "theorem «N.t» : True := True.intro"
    assert GATE.score_rollout(text, FrozenContract("N.t", "True")).hard_reject


def test_type_preserving_order_must_still_match_lexical_lock():
    src = "theorem t (x : Nat) (y : Nat) : x = x := rfl"
    c = FrozenContract.from_reference(src, "t")
    assert GATE.score_rollout(src.replace("x", "z"), c).hard_reject
    assert not GATE.score_rollout(src.replace("rfl", "by rfl"), c).hard_reject


def test_equal_and_unequal_distinct_functions():
    text = "theorem t (x : Nat) : f x = 0 ∧ g x ≠ 0 := proof"
    assert "R2" not in GATE.score_rollout(text).codes


def test_interpolation_and_section_variables_flag_uncertainty():
    assert "R0" in GATE.score_rollout('def x := s!"{foo}"').codes
    assert "R0" in GATE.score_rollout("#eval 1 + 1").codes
    assert not GATE.score_rollout("def «sorry» : Nat := 1").hard_reject
    d = GATE.score_rollout("section\nvariable (h : False)\ninclude h\n" + GOOD + "\nend", LOCK)
    assert d.codes == ("R1",) and not d.hard_reject


def test_package_import_identity():
    from speccone.rlvr_gate import FrozenContract as Contract
    from speccone.rlvr_gate.adapters import rerank_best_of_n as rank
    from speccone.rlvr_gate.core import RLVRSpecGate as Gate

    assert Gate is RLVRSpecGate and Contract is FrozenContract
    assert rank([BAD, GOOD], [1, 0.7], LOCK)[0].index == 1


def test_whitespace_and_repeated_lexer_restarts_keep_locations():
    prefix = ' /- x /- -- -/ -/ def n := " -- \\" " \n' * 40
    d = GATE.score_rollout(prefix + " " * 15000 + BAD + "\n\t" * 500, LOCK)
    assert [(f.rule, f.line) for f in d.rejections] == [("R0", 41)]
    assert not GATE.score_rollout(GOOD + " " * 50000, LOCK).hard_reject
