"""Positive and negative controls for the proof-term return walk.

Run the generated Lean file in a fresh directory. Only this test's source is
compiled. The end-to-end test requires Lean and leanexport 4.36.0 plus the
normal C++17 build prerequisites.
"""

import json
import os
import re
import subprocess
from pathlib import Path

import pytest
from test_native_ir import fixture, write
from test_provenance import Terms

from speccone import flow, native
from speccone.checks import scan
from speccone.export_ir import load_export

LEAN = r"""
namespace Audit
def subValue (x : {_n : Nat // True}) := x.val
def first (x y : Nat) := Prod.fst (x, y)
def second (x y : Nat) := Prod.snd (x, y)
theorem conjL (p q : Prop) (x : p ∧ q) : p := And.left x
theorem conjR (p q : Prop) (x : p ∧ q) : q := And.right x
theorem project (p q : Prop) (hp : p) (hq : q) : q := And.right (And.intro hp hq)
theorem elim (p : Prop) (x : p) : p :=
  Exists.elim (Exists.intro (p := fun _ : Nat => p) 3 x) (fun _ h => h)
theorem fromEx (p : Prop) (h : ∃ _ : Nat, p) : p := Exists.elim h (fun _ hp => hp)
theorem viaOr (p q : Prop) (hp : p) (hq : q) : p :=
  Or.elim (Or.inr hq : p ∨ q) (fun h => h) (fun _ => hp)
theorem subst (p : Nat → Prop) (n : Nat) (x : p n) : p n :=
  Eq.subst (motive := p) (Eq.refl n) x
theorem nonrefl (p : Nat → Prop) (n m : Nat) (h : n = m) (x : p n) : p m :=
  Eq.subst (motive := p) h x
def comp (x y : Nat) := Function.comp (@id Nat) (@Prod.snd Nat Nat) (x,y)
def pos (x y : Nat) := @ite Nat True (.isTrue True.intro) x y
def neg (x y : Nat) := @dite Nat False (.isFalse id) (fun _ => x) (fun _ => y)
def both (p : Prop) [Decidable p] (x y : Nat) := if p then x else y
def same (p : Prop) [Decidable p] (x _y : Nat) := if p then x else x
def differentLiterals (p : Prop) [Decidable p] := if p then 1 else 2
def mk (x y : Nat) := (x,y)
axiom ext (x : Nat) : Nat
opaque secret (x : Nat) : Nat := x
noncomputable def through (x : Nat) := id (ext x)
def throughOpaque (x : Nat) := id (secret x)
noncomputable def discarded (x : Nat) := Prod.fst (x,ext x)
noncomputable def dead (x : Nat) := let _ := ext x; x
def myHelper (x y : Nat) := (y,x)
def helper (x y : Nat) := Prod.snd (myHelper x y)
noncomputable def chosen (h : ∃ _ : Nat, True) : Nat := Classical.choose h
theorem chosenSpec (p : Nat → Prop) (h : ∃ x, p x) : p (Classical.choose h) :=
  Classical.choose_spec h
def decCases (x y : Nat) := @Decidable.byCases True Nat (.isTrue True.intro) (fun _ => x) (fun _ => y)
theorem truth : True := True.intro
theorem fact (p : Prop) (hp : p) : p := hp
theorem wrapped (p : Prop) (hp : p) : p := fact p hp
theorem symmetric (p : Prop) (hp : p) : p :=
  Eq.mp (congrArg (fun x : Prop => x) (Eq.symm (Eq.refl p))) hp
theorem withSuffix (p : Prop) (hp : p) : p :=
  (Eq.ndrec (motive := fun _ : Nat => p → p) (fun h => h) (Eq.symm (Eq.refl 0))) hp
theorem stuckSuffix (p : Prop) (n m : Nat) (e : n = m) (hp : p) : p :=
  (Eq.ndrec (motive := fun _ : Nat => p → p) (fun h => h) e) hp
theorem composition (p q : Prop) (h : p ∧ q) : q :=
  (Function.comp (@id q) (@And.right p q)) h
theorem disjunction (p : Prop) (h : p ∨ p) : p := Or.elim h id id
theorem pair (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq
axiom axA : True
axiom axB : True
axiom blackBox (x : True) : True
theorem opaqueArg : True := id (blackBox axA)
theorem nested : True ∧ True := ⟨axA, axB⟩
theorem nestedClosure : True ∧ (True → True) := ⟨True.intro, fun _ => axB⟩
theorem selected : True := And.left (And.intro axA axB)
theorem closed : True := axA
theorem higher (p : Prop) (f : p → p) (h : p) : p := f h
def discardedCall (n : Nat) (f : Nat → Nat) : Nat := let _ := f n; n
noncomputable def mixed (p : Prop) [Decidable p] (x : Nat) := if p then x else ext x
noncomputable def ignore (x : Nat) := Function.comp (fun _ : Nat => x) ext x
def switched (x y : Nat) := @ite (Nat → Nat) True (.isTrue True.intro)
  (fun z => z) (fun _ => y) x
def asProd (h : Nat × Nat) := ((id h).fst, h.snd)
def uncurried (x y : Nat) := Function.uncurry (fun _ z : Nat => z) (x,y)
def curried (x y : Nat) := Function.curry (@Prod.fst Nat Nat) x y
def viaCast (x : Nat) := cast (Eq.refl Nat) x
def forwardSub (n : Nat) := Subtype.val (Subtype.mk n (True.intro) : {_n : Nat // True})
def matchX (x : Bool) (a b : Nat) := match x with
  | true => a
  | false => b
def choseX (a b : Nat) := matchX false a b
def partialPair (x y : Nat) : Nat :=
  let mk := @Prod.mk Nat Nat x
  Prod.snd (mk y)
noncomputable def byLength (xs : List Nat) (a _b : Nat) : Nat :=
  List.rec (motive := fun _ => Nat) a (fun _ _ acc => acc) xs
noncomputable def emptyList (a b : Nat) : Nat := byLength [] a b
noncomputable def twoElts (a b : Nat) : Nat := byLength [a,b] a b
private def inner (x y : Nat) := id ((y,x).fst)
def byPrivate (x y : Nat) := inner x y
noncomputable def concealed (x : Nat) : Nat := ext x
noncomputable def rootDef (x : Nat) : Nat := concealed x
theorem importedFact : True := True.intro
theorem usesFact : True := id importedFact
end Audit
"""


@pytest.fixture(scope="module")
def exported(tmp_path_factory):
    tmp = tmp_path_factory.mktemp("proof-terms")
    (tmp / "Flow.lean").write_text(LEAN, encoding="utf-8")
    tools = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin"
    env = dict(os.environ, LEAN_PATH=".")
    subprocess.run([tools / "lean", "-o", "Flow.olean", "Flow.lean"], cwd=tmp, env=env, check=True)
    names = [
        "Audit." + s for s in re.findall(r"^(?:noncomputable )?(?:def|theorem) (\w+)", LEAN, re.M)
    ]
    target = tmp / "flow.ndjson"
    with target.open("wb") as stream:
        subprocess.run(
            [tools / "leanexport", "Flow", "--", *names],
            cwd=tmp,
            env=env,
            stdout=stream,
            check=True,
        )
    if not native.available():
        native.build()
    py, cpp = (load_export(target, backend=b) for b in ("python", "native"))
    assert py.meta["lean"]["version"] == "4.36.0"
    assert cpp.stream_digest == py.stream_digest
    assert set(names) <= set(py.decls)
    return py, cpp


@pytest.fixture(scope="module")
def traces(exported):
    py, cpp = exported
    names = {s for s in py.decls if s.startswith("Audit.")}
    out = {}
    for name in sorted(names):
        trace = py.trace(name, symbols=names)
        other = cpp.trace(name, symbols=names)
        assert other == trace, name
        assert (
            json.dumps(other, sort_keys=True).encode() == json.dumps(trace, sort_keys=True).encode()
        )
        out[name.removeprefix("Audit.")] = trace
    return out


def test_ledger_separates_return_from_reachability(monkeypatch):
    if not native.available():
        native.build()
    fixtures = Path(__file__).parent / "fixtures/typeclasses"
    records = []
    for backend in ("python", "native"):
        monkeypatch.setenv("SPECCONE_IR_BACKEND", backend)
        report = scan(
            fixtures / "adversarial/Smuggled.lean",
            export=fixtures / "forwarded.ndjson",
            roots=["forwarded"],
        )
        row = report["ledger"]["rows"][0]
        assert {"resolution", "return_unknown", "return_edges"} <= row["return_path"].keys()
        assert {"status", "unknown", "edges", "input_calls"} == row["reachability"].keys()
        assert "status" not in row["return_path"]
        records.append(json.dumps(row, sort_keys=True).encode())
    assert records[0] == records[1]


def test_lowering_compares_every_slot_and_rec_rhs(exported):
    py, cpp = exported
    plans = {}
    for d in py.decls.values():
        for body in (*d.rules, d.value):
            if body is not None and d.kind in ("rec", "def", "thm"):
                if (p := flow.lower(py, body)) is not None:
                    plans[body] = p
    assert plans == {i: tuple(v) for i, v in cpp.native_transfers.items()}
    assert {p[2] for p in plans.values()} == {flow.INPUT, flow.FIELD, flow.COMPOSE, flow.CALL}


@pytest.mark.parametrize(
    "name,origin",
    [
        ("subValue", "x.val"),
        ("forwardSub", "n"),
        ("first", "x"),
        ("partialPair", "y"),
        ("twoElts", "a"),
        ("emptyList", "a"),
        ("second", "y"),
        ("conjL", "x.left"),
        ("conjR", "x.right"),
        ("project", "hq"),
        ("elim", "x"),
        ("fromEx", "h.#1"),
        ("viaOr", "hp"),
        ("subst", "x"),
        ("viaCast", "x"),
        ("symmetric", "hp"),
        ("withSuffix", "hp"),
        ("comp", "y"),
        ("composition", "h.right"),
        ("curried", "x"),
        ("uncurried", "y"),
        ("pos", "x"),
        ("neg", "y"),
        ("same", "x"),
        ("switched", "x"),
        ("decCases", "x"),
        ("choseX", "b"),
        ("helper", "x"),
        ("wrapped", "hp"),
        ("dead", "x"),
        ("ignore", "x"),
        ("discarded", "x"),
    ],
)
def test_exact_return_slot(traces, name, origin):
    trace = traces[name]
    assert trace["resolution"] == "resolved_from_input"
    assert trace["return_origins"] == [origin]
    assert len(trace["return_binder_ids"]) == 1
    assert trace["return_binder_ids"][0] in {b["id"] for b in trace["return_binders"]}
    assert not trace["external_boundaries"] and not trace["return_unknown"]
    assert trace["constructor"] is None


@pytest.mark.parametrize(
    "name,ctor", [("mk", "Prod.mk"), ("truth", "True.intro"), ("pair", "And.intro")]
)
def test_concrete_constructor(traces, name, ctor):
    trace = traces[name]
    assert trace["resolution"] == "resolved_from_constructor"
    assert trace["constructor"] == ctor
    assert trace["return_origins"] == [] and not trace["return_unknown"]


@pytest.mark.parametrize(
    "name,boundary",
    [
        ("closed", ["Audit.axA"]),
        ("through", ["Audit.ext"]),
        ("throughOpaque", ["Audit.secret"]),
        ("mixed", ["Audit.ext"]),
        ("nested", ["Audit.axA", "Audit.axB"]),
        ("nestedClosure", ["Audit.axB"]),
        ("opaqueArg", ["Audit.blackBox"]),
        ("selected", ["Audit.axA"]),
        ("chosen", ["Classical.choice"]),
        ("chosenSpec", ["Classical.choice"]),
    ],
)
def test_first_opaque_boundary_only(traces, name, boundary):
    trace = traces[name]
    assert trace["resolution"] == "external_boundary"
    assert trace["external_boundaries"] == boundary
    assert trace["boundary_kinds"] == {n: "external_theorem_boundary" for n in boundary}
    assert not trace["constructor"] and not trace["return_origins"]
    assert trace["status"] == "unknown"


@pytest.mark.parametrize(
    "name,reason",
    [
        ("both", "ambiguous"),
        ("differentLiterals", "ambiguous"),
        ("disjunction", "ambiguous"),
        ("matchX", "ambiguous"),
        ("higher", "higher-order"),
        ("stuckSuffix", "transport"),
        ("nonrefl", "transport"),
    ],
)
def test_no_guess_for_unresolved_calls(traces, name, reason):
    t = traces[name]
    assert t["resolution"] == "unresolved"
    assert any(reason in s for s in t["return_unknown"])
    assert not t["external_boundaries"] and not t["return_origins"]
    if name == "higher":
        assert t["input_calls"] == ["f"]


def test_no_cache_for_unknown_or_mixed_results(exported):
    for ir in exported:
        cache = {}
        for name in ("Audit.chosen", "Audit.both", "Audit.higher", "Audit.stuckSuffix"):
            ir.trace(name, cache=cache)
        assert not cache


def test_saturated_local_constructor_helper_without_a_source_symbol(exported):
    for ir in exported:
        t = ir.trace("Audit.helper", symbols={"Audit.helper"})
        assert t["return_origins"] == ["x"]
        assert t["resolution"] == "resolved_from_input"


def test_mutated_named_wrapper_body_is_not_trusted(tmp_path):
    # The declaration spelled id projects the second field, then loses its
    # body altogether. Neither export may receive a name-only identity rule.
    rows = fixture(idx=1)
    rows[7]["str"]["str"] = "id"
    for missing in (False, True):
        if missing:
            del rows[-13]["thm"]["value"]
        path = write(tmp_path / "alias.ndjson", rows)
        if not native.available():
            native.build()
        values = [load_export(path, backend=b).trace("root") for b in ("python", "native")]
        assert values[0] == values[1]
        if missing:
            assert values[0]["resolution"] == "external_boundary"
            assert not values[0]["return_origins"]
        else:
            assert values[0]["return_origins"] == ["x.other"]


def test_synthetic_helper_field_reordering_and_source_boundary():
    t = Terms()
    t.record()
    x, y = t.expr("bvar", 1), t.self_ref
    t.decl("localPair", t.lam("x", t.lam("y", t.app("R.mk", y, x))), "def")
    t.decl("selected", t.lam("x", t.lam("y", t.proj(0, t.app("localPair", x, y)))))
    t.decl("blocked", None)
    t.decl("through", t.lam("x", t.app("blocked", y)))
    t.ir.finish()
    assert t.ir.trace("selected", symbols={"selected"})["return_origins"] == ["y"]
    stopped = t.ir.trace("through")
    assert stopped["resolution"] == "external_boundary"
    assert stopped["external_boundaries"] == ["blocked"]
    assert not stopped["result"]


def test_cycle_and_budgets_do_not_certify():
    t = Terms()
    t.record()
    t.decl("loop", t.lam("x", t.app("loop", t.self_ref)))
    t.decl("ret", t.lam("x", t.proj(0, t.self_ref)))
    t.ir.finish()
    for name, options in (("loop", {}), ("ret", {"budget": 0}), ("ret", {"path_limit": 0})):
        result = t.ir.trace(name, **options)
        assert result["resolution"] == "unresolved"
        assert result["return_unknown"] and not result["return_origins"]


def test_no_witness_projection_for_choice_of_a_known_constructor():
    t = Terms()
    t.record()
    t.decl("Classical.choice", None, "axiom")
    t.decl("choose", t.lam("x", t.app("Classical.choice", t.app("R.mk", t.self_ref, t.self_ref))))
    t.ir.finish()
    result = t.ir.trace("choose")
    assert result["resolution"] == "external_boundary"
    assert result["external_boundaries"] == ["Classical.choice"]


def test_unconstructed_recursive_major_is_a_local_stop(traces):
    trace = traces["byLength"]
    assert trace["resolution"] == "unresolved"
    assert any("symbolic recursion List.rec" in x for x in trace["return_unknown"])
    assert not any("budget" in x or "recursion limit" in x for x in trace["return_unknown"])
    assert trace["return_steps"] + trace["observation_steps"] <= 60000


def test_demand_unfolds_safe_definitions_without_crossing_theorems(exported):
    for ir in exported:
        # The reader sees a private Lean declaration with a module prefix.
        assert any(n.startswith("_private.") and n.endswith(".Audit.inner") for n in ir.decls)
        t = ir.trace("Audit.byPrivate", symbols={"Audit.byPrivate", "Audit.inner"})
        assert t["resolution"] == "resolved_from_input" and t["return_origins"] == ["y"]
        through = ir.trace("Audit.rootDef", symbols={"Audit.rootDef"})
        assert through["boundary_kinds"] == {"Audit.ext": "external_theorem_boundary"}
        assert any("external_definition_boundary Audit.concealed" in s for s in through["unknown"])
        opened = ir.trace("Audit.rootDef", symbols={"Audit.rootDef", "Audit.concealed"})
        assert opened["return_unknown"] == through["return_unknown"]
        blocked = ir.trace("Audit.usesFact", symbols={"Audit.usesFact"})
        assert blocked["boundary_kinds"] == {"Audit.importedFact": "external_theorem_boundary"}
        assert blocked["resolution"] == "external_boundary"
        local = ir.trace("Audit.usesFact", symbols={"Audit.usesFact", "Audit.importedFact"})
        assert local["resolution"] == "resolved_from_constructor"
        assert local["constructor"] == "True.intro"


def test_project_match_does_not_authorize_an_arbitrary_namespace():
    symbols = {"Project.helper", "Project.Foo"}
    assert flow.local_helper("_private.Project.Sub.0.Project.helper._proof_2", symbols)
    assert flow.local_helper("Project.Foo.ext", symbols)
    assert not flow.local_helper("Project.unknown._proof_1", symbols)
    assert not flow.local_helper("Project.helper.someOtherTheorem", symbols)


def test_transparent_name_cannot_override_an_axiom():
    t = Terms()
    t.decl("id", None, "axiom")
    t.decl("root", t.lam("x", t.app("id", t.sort, t.self_ref)))
    t.ir.finish()
    result = t.ir.trace("root")
    assert result["resolution"] == "external_boundary"
    assert result["boundary_kinds"] == {"id": "external_theorem_boundary"}


def test_unconstructed_function_is_a_use_not_a_projection(traces):
    assert traces["higher"]["return_origins"] == []
    assert traces["higher"]["input_calls"] == ["f"]
    assert any("Audit.ext" in e for e in traces["dead"]["unknown"])
    assert not traces["dead"]["return_unknown"]
    discarded = traces["discardedCall"]
    assert discarded["input_calls"] == ["f"]
    assert discarded["return_origins"] == ["n"]
    assert not discarded["return_unknown"]
    assert not any(e["kind"] == "consumes" for e in discarded["return_edges"])


def test_budget_is_shared(exported):
    for ir in exported:
        trace = ir.trace("Audit.composition", budget=2)
        assert trace["resolution"] == "unresolved"
        assert trace["return_steps"] + trace["observation_steps"] <= 2
        assert any("evaluation budget" in x for x in trace["return_unknown"])
