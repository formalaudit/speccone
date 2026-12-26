"""Candidate reachability, uninhabited inputs and advisory-only drift."""

import json
import shutil
from pathlib import Path

import pytest
from jsonschema import Draft4Validator

from speccone.canonical import digest
from speccone.checks import Analyzer, scan
from speccone.cli import main
from speccone.cone import dossier
from speccone.diff import diff, render
from speccone.parser import Project, parse_repo
from speccone.rlvr_gate import FrozenContract, RLVRSpecGate
from speccone.sarif import sarif

FIX = Path(__file__).parent / "fixtures/typeclasses"
CLASS = "class C (n : Nat) : Prop where\n  upper : n ≤ n + 1\n"
GENUINE = "instance ok (n : Nat) : C n := ⟨Nat.le_succ n⟩\n"
THM = "theorem good (n : Nat) [h : C n] : n ≤ n + 1 := h.upper\n"


def project(text, **companion):
    return Project({"Main.lean": text, **{k + ".lean": v for k, v in companion.items()}})


def status(p, root="good"):
    (binding,) = p.instances.bindings[root]
    return binding["status"]


def test_missing_local_and_projection_signals():
    r = scan(FIX / "adversarial")
    assert r["mode"] == "source" and not r["evidence"]["export"]
    assert len(r["findings"]) == 6
    for root, step in [
        ("forwarded", "SmuggledClass.upper"),
        ("named", "inst.upper"),
        ("unreachableLocal", "LocalBound.upper"),
    ]:
        findings = [f for f in r["findings"] if root in f["roots"]]
        assert [f["rule"] for f in findings] == ["S1", "S2"]
        assert findings[1]["evidence"]["step"] == step
        assert {f["origin"] for f in findings} == {"source_guess"}
        assert findings[0]["evidence"]["class_line"] == 1
        assert findings[1]["evidence"]["field_line"] == 2
    rows = {r["root_name"]: r for r in r["ledger"]["rows"]}
    assert "local_instances" not in rows["omitted"] and "local_instances" not in rows["external"]
    assert rows["named"]["assumption_tree"][0]["binders"] == ["inst"]
    assert (
        rows["unreachableLocal"]["local_instances"]["LocalBound"][0]["excluded"][0]["reason"]
        == "out_of_scope"
    )
    assert all(row["outcome"] == "REVIEW" for row in rows.values())
    run = sarif(r)
    Draft4Validator(
        json.loads((FIX.parents[1] / "schema/sarif-schema-2.1.0.json").read_bytes())
    ).validate(run)
    assert run["runs"][0]["results"][0]["properties"]["instance"]["class_file"] == "Hidden.lean"


def test_candidate_in_minimal_cone_and_ledger(tmp_path):
    p = parse_repo(FIX / "clean")
    assert p.cone("checked", semantic=True) == {"Audit.Bound", "boundAt", "checked"}
    assert p.cone("checked", candidates=False) == {"Audit.Bound", "checked"}
    engine = Analyzer(p)
    r = engine.run()
    assert not r["findings"]
    compact = dossier(engine, r, "checked")
    assert compact["instance_candidate_edges"] == {"checked": ["boundAt"]}
    assert "boundAt" not in compact["source_edges"]["checked"]
    assert {d["name"] for d in compact["declarations"]} == set(compact["semantic_closure"])
    assert any(
        d["role"] == "instance_candidate" and "le_succ" in d["source"]
        for d in compact["declarations"]
    )
    scan_result = scan(FIX / "clean", cone_out=tmp_path)
    ledger = scan_result["ledger"]
    assert ledger["row_digest"] == digest(ledger["rows"])
    (row,) = ledger["rows"]
    assert row["assumption_tree"][0]["role"] == "instance"
    assert row["assumption_tree"][0]["producers"][0]["name"] == "boundAt"
    assert row["kernel_status"] == "unavailable"
    assert any(e.get("relation") == "instance_candidate" for e in row["edges"])
    assert not any(e["kind"] != "source_guess" for e in row["edges"])
    assert sarif(scan_result)["runs"][0]["properties"]["local_instances"]


@pytest.mark.parametrize(
    "swap,reason",
    [
        ("Projection", "unresolved_prerequisite"),
        ("Axiom", "unverified_body"),
        ("Sorry", "unverified_body"),
        ("Circular", "circular"),
    ],
)
def test_cross_file_revision(tmp_path, swap, reason, capsys):
    old = FIX / "clean"
    new = shutil.copytree(old, tmp_path / "new")
    shutil.copy(FIX / f"variants/{swap}.lean", new / "Proofs.lean")
    assert (old / "Main.lean").read_bytes() == (new / "Main.lean").read_bytes()
    data = diff(old, new)
    (change,) = data["changes"]
    assert change["change"] == "instance_changed" and change["instances_changed"]
    assert change["proof_closure_changed"] and change["definitions_changed"]
    assert not change["root_proof_changed"] and not change["type_changed"]
    assert not change["field_uses_changed"]
    assert reason in change["new_instances"][0]["candidates"][0]["reasons"]
    assert "Proofs.lean" in render(data)
    assert main(["diff", str(old), str(new), "--json"]) == 0
    assert json.loads(capsys.readouterr().out) == data
    (row,) = scan(new)["ledger"]["rows"]
    assert row["trust_violations"] == [] and row["outcome"] == "REVIEW"
    assert row["producer_status"]["Audit.Bound"] == "unlocated"
    assert {f["rule"] for f in row["signals"]} >= {"S1", "S2"}
    if swap in ("Sorry", "Axiom"):
        assert any(f["rule"] == "S0" for f in row["signals"])


def test_change_between_valid_candidates_is_visible(tmp_path):
    old = FIX / "clean"
    new = shutil.copytree(old, tmp_path / "new")
    f = new / "Proofs.lean"
    f.write_text(f.read_text().replace("Nat.le_succ n", "by exact Nat.le_succ n"))
    (change,) = diff(old, new)["changes"]
    assert change["instances_changed"] and not change["producers_changed"]
    assert not scan(new)["findings"]


@pytest.mark.parametrize(
    "prefix,visible",
    [
        ("", True),
        ("private ", False),
        ("local ", False),
        ("protected ", True),
        ("module\n", False),
        ("module\npublic ", True),
    ],
)
def test_import_visibility(prefix, visible):
    module = prefix.startswith("module")
    defs = "import Defs\n" + prefix + GENUINE
    if module:
        defs = "module\npublic import Defs\n" + prefix.removeprefix("module\n") + GENUINE
    p = project("import Proofs\n" + THM, Defs=CLASS, Proofs=defs)
    assert ("ok" in p.cone("good")) == visible
    assert status(p) == ("candidate" if visible else "unlocated")


@pytest.mark.parametrize("opening", ["open scoped Rules", "open Rules", "open scoped Rules in"])
def test_scoped_open(opening):
    lib = CLASS + "namespace Rules\nscoped " + GENUINE + "end Rules\n"
    p = project("import Lib\n" + opening + "\n" + THM + THM.replace("good", "other"), Lib=lib)
    assert status(p) == "candidate"
    assert status(p, "other") == ("unlocated" if opening.endswith(" in") else "candidate")
    assert status(project("import Lib\n" + THM, Lib=lib)) == "unlocated"


def test_local_instance_separate_lexical_blocks():
    p = project(
        CLASS
        + "section\nlocal "
        + GENUINE
        + THM
        + "end\nsection\n"
        + THM.replace("good", "later")
        + "end\n"
    )
    assert status(p) == "candidate" and status(p, "later") == "unlocated"
    assert status(project(CLASS + THM + GENUINE)) == "unlocated"
    assert (
        status(project("import Defs\n" + THM, Defs=CLASS, Other="import Defs\n" + GENUINE))
        == "unlocated"
    )


@pytest.mark.parametrize(
    "form",
    [
        "@[instance] def ok (m : Nat) : C m := ⟨Nat.le_succ m⟩",
        "def ok (m : Nat) : C m := ⟨Nat.le_succ m⟩\nattribute [instance] ok",
        "abbrev ok (m : Nat) : C m := ⟨Nat.le_succ m⟩\nattribute [local instance] ok",
        "abbrev Alias := C\ninstance ok (m : Nat) : Alias m := ⟨Nat.le_succ m⟩",
        "def Alias (k : Nat) := C k\ninstance ok (m : Nat) : Alias m := ⟨Nat.le_succ m⟩",
        "abbrev Alias (k : Nat) : Prop := C k\ninstance ok (m : Nat) : Alias m := ⟨Nat.le_succ m⟩",
        "instance (priority := low) ok (m : Nat) : C m := ⟨Nat.le_succ m⟩",
    ],
)
def test_attribute_and_alias(form):
    p = project(CLASS + form + "\n" + THM)
    assert status(p) == "candidate"
    assert "ok" in p.cone("good", semantic=True)
    assert not Analyzer(p).run()["findings"]


def test_class_attribute_and_disable():
    p = project(
        CLASS.replace("class", "structure")
        + "attribute [class] C\n"
        + GENUINE
        + "attribute [-instance] ok\n"
        + THM
    )
    assert status(p) == "unlocated"
    p = project(CLASS + GENUINE.replace("instance", "def") + THM)
    assert status(p) == "unlocated"


def test_aliased_theorem_and_imported_attribute():
    p = project(
        "import Instances\nopen P\n" + THM.replace(": C", ": Alias"),
        Defs="namespace P\n" + CLASS + "abbrev Alias := C\nend P\n",
        Instances="import Defs\nopen P\n"
        + GENUINE.replace("instance", "def")
        + "attribute [instance] ok\n",
    )
    assert status(p) == "candidate"
    assert {"P.C", "P.Alias", "ok"} <= p.cone("good", semantic=True)
    assert not Analyzer(p).run()["findings"]


def test_section_include_omit_and_anonymous():
    p = project(
        CLASS
        + """section
variable (n : Nat) [C n]
theorem implicit : n ≤ n + 1 := C.upper
omit [C n] in
theorem omitted : n ≤ n + 1 := Nat.le_succ n
theorem unrelated : True := True.intro
include n in
theorem included : True := True.intro
end
section
variable (m : Nat) [h : C m]
include h in
theorem forced : True := True.intro
omit h in
theorem omittedNamed : m ≤ m + 1 := Nat.le_succ m
end
"""
    )
    assert set(p.instances.bindings) == {"implicit", "included", "forced"}
    assert all("C" in p.cone(n, semantic=True) for n in p.instances.bindings)
    assert set(Analyzer(p).run()["headlines"]["omitted"]["hypotheses"]) == set()


@pytest.mark.parametrize(
    "bad",
    [
        "instance : C 0 := ⟨Nat.le_succ 0⟩",
        "instance (m : Nat) (h : m ≤ m + 1) : C m := ⟨h⟩",
        "instance (m : Nat) [h : C m] : C m := h",
        "instance (m : Nat) : C m := by inferInstance",
        "instance (m : Nat) : C m := by sorry",
        "def loophole (m : Nat) : C m := by sorry\ninstance (m : Nat) : C m := loophole m",
    ],
)
def test_reject_laundering_or_wrong_index(bad):
    p = project(CLASS + bad + "\n" + THM)
    assert status(p) == "unlocated"
    assert [f["rule"] for f in Analyzer(p).run()["findings"] if f["roots"]] == ["S1", "S2"]


def test_indirect_cycle_and_base_case():
    code = (
        CLASS
        + """class D (n : Nat) : Prop where
  ok : n ≤ n + 1
instance d (n : Nat) [v : C n] : D n := ⟨v.upper⟩
instance c (n : Nat) [v : D n] : C n := ⟨v.ok⟩
"""
    )
    assert status(project(code + THM)) == "unlocated"
    p = project(code + "instance base (n : Nat) : D n := ⟨Nat.le_succ n⟩\n" + THM)
    assert status(p) == "candidate" and {"base", "c", "d"} <= p.cone("good", semantic=True)
    assert not Analyzer(p).run()["findings"]


def test_named_and_qualified_projection_ignore_comments_and_data():
    code = (
        "namespace P\n"
        + CLASS
        + "end P\n"
        + THM.replace(": C", ": P.C").replace("h.upper", "by exact P.C.upper")
    )
    p = project(code)
    assert p.instances.bindings["good"][0]["projections"][0]["step"] == "P.C.upper"
    p = project(
        "class C where\n  value : Nat\ntheorem t [c : C] : True := by\n  -- exact c.value\n  trivial"
    )
    assert [f["rule"] for f in Analyzer(p).run()["findings"]] == ["S1"]


def test_external_classes_not_inferred_from_names():
    p = project("""namespace Other
class Add (α : Type) where
  field : True
end Other
theorem test (α : Type) [Add α] [DecidableEq α] [Monoid α] [Fintype α]
    [MeasurableSpace α] [Inhabited α] [Nonempty α] [LinearOrder α] : True := True.intro
""")
    assert not p.instances.bindings and not Analyzer(p).run()["findings"]


def test_advisory_only_trusted_companions():
    source = (FIX / "clean/Main.lean").read_text()
    files = {f.name: f.read_text() for f in (FIX / "clean").glob("*.lean") if f.name != "Main.lean"}
    gate = RLVRSpecGate()
    assert not gate.score_rollout(source, local_sources=files).findings
    files["Proofs.lean"] = (FIX / "variants/Projection.lean").read_text()
    decision = gate.score_rollout(source, local_sources=files)
    assert decision.codes == ("R2", "R3") and not decision.hard_reject and decision.reward == 1
    assert not gate.score_rollout(
        source,
        FrozenContract("checked", pre_existing_structures={"Audit.Bound"}),
        local_sources=files,
    ).findings
    assert gate.score_rollout(CLASS + THM).codes == ("R2", "R3")
    assert not gate.score_rollout(CLASS + GENUINE + THM).findings
    assert gate.score_rollout(CLASS + THM.replace("h.upper", "by sorry")).hard_reject


def test_module_reexport_boundary():
    defs = "module\npublic " + CLASS
    for modifier, present in (("", False), ("public ", True)):
        p = project("import Via\n" + THM, Defs=defs, Via="module\n" + modifier + "import Defs\n")
        assert ("good" in p.instances.bindings) == present


def test_namespace_selectors_and_hiding():
    defs = "namespace N\n" + CLASS + "end N\n"
    for mode, found in [
        ("open N hiding C", False),
        ("open N (C)", True),
        ("open N (Other)", False),
    ]:
        p = project("import Lib\n" + mode + "\n" + THM, Lib=defs)
        assert ("good" in p.instances.bindings) == found
        assert bool(Analyzer(p).run()["findings"]) == found


def test_search_budget_and_cyclic_alias_are_bounded():
    code = """class C (α : Type) : Prop where
  ok : True
instance (α : Type) [C (Prod α α)] : C α := ⟨True.intro⟩
theorem good [C Nat] : True := C.ok (α := Nat)
"""
    p = project(code)
    assert status(p) == "unknown" and p.diagnostics
    assert not Analyzer(p).run()["findings"]
    assert not RLVRSpecGate().score_rollout(code).hard_reject
    p = project(CLASS + "abbrev A := B\nabbrev B := A\n" + THM.replace(": C", ": A"))
    assert not p.instances.bindings


def test_two_distinct_binder_indices():
    p = project(
        CLASS
        + "instance : C 0 := ⟨Nat.le_succ 0⟩\n"
        + "theorem t [x : C 0] [y : C 1] : 1 ≤ 1 + 1 := y.upper"
    )
    r = Analyzer(p).run()
    assert [b["status"] for b in p.instances.bindings["t"]] == ["candidate", "unlocated"]
    assert [f["evidence"]["target"] for f in r["findings"]] == ["C 1", "C 1"]


def test_trust_only_on_explicit_path_and_unrelated_drift(tmp_path):
    a = tmp_path / "a"
    a.mkdir()
    b = tmp_path / "b"
    b.mkdir()
    for folder in [a, b]:
        (folder / "Defs.lean").write_text(CLASS)
        (folder / "Main.lean").write_text("import Defs\n" + THM)
    (b / "Other.lean").write_text("import Defs\n" + GENUINE)
    (change,) = diff(a, b)["changes"]
    assert not change["proof_changed"] and not change["instances_changed"]
    assert change["change"] == "still_conditional"
    (a / "Main.lean").write_text(
        CLASS
        + "instance bad (n : Nat) : C n := by sorry\n"
        + THM.replace("h.upper", "(@bad n).upper")
    )
    (row,) = scan(a)["ledger"]["rows"]
    assert row["artifact_trust"] == "TRUST_BLOCK" and row["trust_violations"] == ["bad"]


def test_no_bracket_false_alarm_in_result():
    p = project(CLASS + "theorem t (n : Nat) : [C n] = [C n] := by simp")
    assert not p.instances.bindings and not Analyzer(p).run()["findings"]


def test_alias_expansion_and_fact_forwarding():
    p = project(
        CLASS
        + "abbrev A (k : Nat) := C k\ninstance (n : Nat) [h : Fact (n ≤ n + 1)] : A n := ⟨h.out⟩\n"
        + THM.replace("h : C", "h : A")
    )
    assert status(p) == "unlocated"
    assert p.instances.bindings["good"][0]["candidates"][0]["reasons"] == ["additional_premise"]
