import json

import pytest
from public_bundles import INDEX, corpus_root

from speccone.canonical import file_hash
from speccone.checks import Analyzer, scan
from speccone.export_ir import ExportIR, load_export
from speccone.parser import Project, parse_repo
from speccone.reverse_index import ReverseIndex


@pytest.fixture(scope="module")
def bundles():
    if not corpus_root():
        pytest.skip("set LEAN_BUNDLE_ROOT to use opt-in read-only projects")
    return corpus_root()


@pytest.mark.kernel
def test_m1_real_lean4export_bvar_14_and_bridge(bundles):
    source = INDEX["minkowski"].repo(bundles)
    path = source / "export.ndjson.gz"
    assert file_hash(path) == "d02eaf6124de91d57cf4b5f13659195b4dee18d0f5feb55a58ad217540cb427a"
    ir = load_export(path)
    ns = "MinkowskiPosCurv3Periodic."
    root = ns + "theorem_1_1_no_open_family"
    projection = ns + "OpenFamilyGeometricHypotheses.naanaaBridge"
    assert len(ir.tags) == 3514174 and len(ir.decls) == 31580
    assert {
        x["parent"]: x["name"]
        for n in [root, projection]
        for x in ir.bindings(n)
        if x["expr"] == 14 and x["parent"] in (3513030, 3512710, 3512734)
    } == {3513030: "H", 3512710: "self", 3512734: "hAlg"}
    assert ir.head(3513037) == (ns + "theorem_6_1_algebraic", [3512704, 3513030, 3513033, 3513036])
    proof = ir.proof_closure(root)
    assert ns + "theorem_6_1_algebraic" in proof - ir.spec_closure(root)
    assert ns + "section6_exclude_NAANAA" in proof
    events = ir.trace(root, symbols=parse_repo(source).decls)["edges"]
    assert any(
        e["kind"] == "projection"
        and e["expr"] == 3513030
        and e["index"] == 1
        and e["origins"] == ["H.naanaaBridge"]
        for e in events
    )
    assert any(e["target"] == "hNAANAA" and e["origins"] == ["H.naanaaBridge"] for e in events)
    assert any(
        e["target"] == "Nonempty.casesOn"
        and e.get("actual") == 8013
        and "H.naanaaBridge" in e["origins"]
        for e in events
    )
    assert any(
        e["expr"] == 3136308
        and e["kind"] == "argument"
        and any(s.startswith("H.naanaaBridge") for s in e["origins"])
        for e in events
    )


@pytest.mark.kernel
def test_h1_hermite_export_and_reverse_index(bundles):
    source = INDEX["hermite"].repo(bundles)
    p = parse_repo(source)
    path = source / "hermite_beyond_pi_sq_export.ndjson.gz"
    assert file_hash(path) == "4d52366b849618283da4d62727c96bad07ec3d166769711d73efe9abdc165b7d"
    ir = load_export(path)
    assert len(ir.tags) == 9056545
    index = ReverseIndex(p, ir)
    ns = "HermiteBeyondPiSq."
    rec = ns + "NormalizedCrossingPair"
    result = index.describe(rec)
    assert result["applied"] and result["range_coverage"] == "unknown"
    norm = ns + "CrossingPair.normalize"
    assert any(
        x["name"] == norm and x["origin"] == "export_observed" and x["indices"]
        for x in result["producers"]
    )
    consumer = ns + "crossingPair_r_sq_rho_le"
    assert norm in ir.refs(consumer, "value")
    for kind, theorem in [("cone", "thm_A"), ("lattice", "thm_C_eventually")]:
        producer = ns + kind + "CrossingPair"
        assert any(
            x["producer"] == producer
            and x["through"] == norm
            and x["consumer"] == consumer
            and "P.supM ^ (1 / m) * q" in x["index_substitution"]
            and ns + theorem in x["common_callers"]
            for x in result["paths"]
        )
        assert {norm, consumer, producer} <= ir.proof_closure(ns + theorem)
    assert not any(
        f["rule"] == "S1" and f["declaration"] == rec for f in Analyzer(p).run()["findings"]
    )


@pytest.mark.bundles
def test_smooth_vs_sharp_and_magnetic_readbacks(bundles):
    smooth, sharp, magnetic = [
        scan(INDEX[k].repo(bundles)) for k in ("smooth", "sharp", "magnetic")
    ]
    assert any(
        f["rule"] == "S1"
        and f["declaration"].endswith(".SingleBatchCutRule")
        and f["evidence"]["scope"] == "unlocated"
        for f in smooth["findings"]
    )
    assert any(f["rule"] == "S2" and "R.vol_cut" in f["message"] for f in smooth["findings"])
    assert sharp["risk_score"] == magnetic["risk_score"] == 0
    assert len([f for f in magnetic["findings"] if f["rule"] == "S3"]) >= 8


class Terms:
    """Build small typed-shape fixtures with actual de Bruijn indices."""

    def __init__(self):
        self.ir = ExportIR()
        self.ids = {"": 0}
        self.sort = self.expr("sort", 0)
        self.self_ref = self.expr("bvar", 0)

    def name(self, n):
        if n not in self.ids:
            pre, _, part = n.rpartition(".")
            parent = self.name(pre)
            self.ids[n] = len(self.ids)
            self.ir.add({"in": self.ids[n], "str": dict(pre=parent, str=part)})
        return self.ids[n]

    def expr(self, k, p):
        i = len(self.ir.tags)
        self.ir.add({"ie": i, k: p})
        return i

    def const(self, name):
        return self.expr("const", dict(name=self.name(name), us=[]))

    def app(self, name, *args):
        fn = self.const(name) if isinstance(name, str) else name
        for arg in args:
            fn = self.expr("app", dict(fn=fn, arg=arg))
        return fn

    def lam(self, n, body):
        return self.expr(
            "lam", dict(name=self.name(n), type=self.sort, body=body, binderInfo="default")
        )

    def decl(self, n, v, kind="thm", **kw):
        self.ir._decl(kind, dict(name=self.name(n), type=self.sort, value=v, **kw))

    def proj(self, idx, obj):
        return self.expr("proj", dict(idx=idx, typeName=self.name("R"), struct=obj))

    def record(self):
        self.decl("R", None, "inductive", ctors=[self.name("R.mk")])
        self.decl("R.mk", None, "ctor", induct=self.name("R"), numFields=2)
        self.decl("R.vol_cut", self.lam("self", self.proj(0, self.self_ref)), "def")
        self.decl("R.other", self.lam("self", self.proj(1, self.self_ref)), "thm")


@pytest.mark.parametrize("depth", [0, 1, 3, 32])
@pytest.mark.parametrize("named", [True, False])
def test_p1a_hidden_projection_and_cross_call_substitution(depth, named):
    t = Terms()
    t.record()
    body = t.app("R.vol_cut", t.self_ref) if named else t.proj(0, t.self_ref)
    for j in range(depth):
        t.decl(f"helper{j}", t.lam(f"arg{j}", body))
        body = t.app(f"helper{j}", t.self_ref)
    t.decl("root", t.lam("R", body))
    t.ir.finish()
    trace = t.ir.trace("root")
    assert trace["result"] == ["R.vol_cut"] and trace["status"] == "may_flow"
    assert len([e for e in trace["edges"] if e["kind"] == "substitution"]) == depth
    assert any(e["kind"] == "projection" and e["target"] == "R.vol_cut" for e in trace["edges"])
    assert t.ir.trace("root", budget=1)["status"] == "unknown"
    assert t.ir.spec_closure("root") == {"root"}
    assert any(e["kind"] == "value" for e in t.ir.provenance_edges("root"))


def test_component_selection_actuals_and_let_scope():
    t = Terms()
    t.record()
    x = t.expr("bvar", 1)
    pair = t.app("R.mk", x, t.self_ref)
    t.decl("pair", t.lam("x", t.lam("y", pair)), "def")
    applied = t.app("pair", t.self_ref, x)
    let = t.expr(
        "letE",
        dict(
            name=t.name("pair"),
            type=t.sort,
            value=applied,
            body=t.app("R.other", t.self_ref),
            nondep=False,
        ),
    )
    t.decl("root", t.lam("first", t.lam("second", let)))
    t.ir.finish()
    assert t.ir.trace("root")["result"] == ["first"]
    assert any(e["name"] == "pair" for e in t.ir.bindings("root"))


def test_transport_and_unknown():
    t = Terms()
    t.record()
    t.decl("Eq.mp", t.lam("p", t.self_ref), "def")
    t.decl("root", t.lam("h", t.app("Eq.mp", t.app("R.vol_cut", t.self_ref))))
    t.decl("opaque", None)
    t.decl("missing", t.lam("h", t.app("opaque", t.self_ref)))
    t.ir.finish()
    assert t.ir.trace("root")["result"] == ["h.vol_cut"]
    assert any(e["kind"] == "transport" for e in t.ir.trace("root")["edges"])
    assert t.ir.trace("missing")["status"] == "unknown"
    assert t.ir.audit("missing")["status"] == "incomplete"


def test_tr2_bad_names_binding_projection_and_duplicate_keys(tmp_path):
    t = Terms()
    t.record()
    t.proj(2, t.self_ref)
    with pytest.raises(ValueError, match="bounds"):
        t.ir.finish()
    with pytest.raises(ValueError, match="unbound"):
        t.decl("dangling", t.self_ref)
    n = t.name("3")
    m = len(t.ir.names)
    t.ir.add({"in": m, "num": {"pre": 0, "i": 3}})
    assert t.ir.names[n] != t.ir.names[m]
    f = tmp_path / "bad.ndjson"
    f.write_text('{"meta":{"format":{"version":"3.1.0"}}}\n{"ie":0,"sort":0,"sort":0}')
    with pytest.raises(ValueError, match="duplicate JSON"):
        load_export(f)


def test_source_helper_long_body_and_index():
    src = (
        """structure R where
  opaqueName : True
theorem innermost (X : R) : True := by
"""
        + "  skip\n" * 36
        + """  exact X.opaqueName
theorem h2 (Z : R) : True := innermost Z
theorem h1 (Z : R) : True := h2 Z
theorem final (h : R) : True := h1 h
"""
    )
    engine = Analyzer(Project({"Main.lean": src}))
    assert any(
        "final" in f["roots"] and "X.opaqueName" in f["message"] for f in engine.run()["findings"]
    )


def test_reverse_choice_index_and_local_witness():
    p = Project(
        {
            "Main.lean": """structure R where
  ok : True
theorem hasR : Nonempty R := ⟨⟨trivial⟩⟩
noncomputable def chosen : R := Classical.choice hasR
instance : Inhabited R := ⟨chosen⟩
theorem uses : True := by
  let x : R := ⟨trivial⟩
  exact x.ok
"""
        }
    )
    i = ReverseIndex(p)
    assert "chosen" in i.calls["Classical.choice"] and i.instances
    assert {"chosen", "hasR", "uses"} <= {e["name"] for e in i.producers["R"]}


@pytest.mark.bundles
@pytest.mark.parametrize(
    "case,filename,line,root,scope,proof,expect",
    [
        (
            "brown",
            "SPEC_GATE_FIDELITY.md",
            44,
            "BrownErdosSosV200.Bundle.gate07_boundaryMinimizersProp35",
            "full",
            "fragment",
            "P0_REPORT",
        ),
        (
            "wahl",
            "FINAL_4K_STATUS.md",
            3,
            "Wahl.Theorem11_spec",
            "partial",
            "readback_only",
            "HONEST_PARTIAL",
        ),
        (
            "wahl",
            "FINAL_4K_STATUS.md",
            3,
            "Wahl.Theorem65_spec",
            "partial",
            "readback_only",
            "HONEST_PARTIAL",
        ),
    ],
)
def test_disclosure_inventory_fixtures(
    bundles, tmp_path, case, filename, line, root, scope, proof, expect
):
    """Real anchors and source inventory. Sign-off is simulated for policy testing."""
    from dataclasses import replace

    from speccone.canonical import digest
    from speccone.contracts import Contract
    from speccone.ledger import Review, adjudicate, bind_contract

    repo = INDEX[case].repo(bundles)
    quote = (repo / filename).read_text().splitlines()[line - 1]
    m = dict(
        file=filename,
        clause="release",
        roots=[root],
        scope=scope,
        quote=quote,
        role="release",
        direction="disclosure",
    )
    mapping = tmp_path / "scope.json"
    mapping.write_text(json.dumps([m]))
    r = scan(repo, mapping=mapping)
    row = r["ledger"]["rows"][0]
    assert row["outcome"] == "REVIEW" and row["qualifier_span"]["line"] == line
    if case == "wahl":
        assert "no Lean proofs here" in quote and row["proof_scope"] == "readback_only"
        assert "Wahl.verified_bundle" in r["headlines"]
    else:
        assert "every boundary" in quote
        assert "sufficiently large" in (repo / "paper/main.tex").read_text().splitlines()[615]
        parts = r["headlines"]["BrownErdosSosV200.Bundle.gate09_mainDensityThm11"]["components"]
        assert [len(x["inputs"]) for x in parts] == [0, 0, 1]
        assert parts[-1]["inputs"][0].endswith(".GJKKLPPackingHyp")
    c = replace(Contract(**row["contract"]), material=True, provenance="test-only review")
    row = bind_contract(row, c)
    oid = row["obligation_id"]
    inv = dict(
        complete=True,
        snapshot_id=row["snapshot_id"],
        obligation_id=oid,
        items=sorted(r["headlines"]),
    )
    review = Review(
        oid,
        "fixture reviewer",
        scope,
        proof,
        "report_conflict" if case == "brown" else "matches",
        "scope fixture",
        digest(inv),
    )
    signed = adjudicate(row, c, reviews=[review], inventory=inv)
    assert signed["outcome"] == expect
    assert signed["artifact_trust"] == "NOT_CHECKED"
    assert not any(x["outcome"].startswith("P0") for x in r["ledger"]["rows"])


def test_structural_hash_survives_id_shift_but_not_redefinition():
    def fingerprint(pad, idx):
        t = Terms()
        for i in range(pad):
            t.expr("natVal", str(i))
            t.name("padding" + str(i))
        t.record()
        t.decl("root", t.lam("obj", t.proj(idx, t.self_ref)))
        t.ir.finish()
        return t.ir.fingerprints("root")

    a = fingerprint(0, 0)
    assert a == fingerprint(7, 0)
    b = fingerprint(0, 1)
    assert a["type_digest"] == b["type_digest"] and a["proof_digest"] != b["proof_digest"]


def test_recursive_flow_is_bounded():
    t = Terms()
    t.record()
    t.decl("recLoop", t.lam("r", t.app("recLoop", t.app("R.other", t.self_ref))))
    t.ir.finish()
    trace = t.ir.trace("recLoop", path_limit=3)
    assert trace["status"] == "unknown" and any("field path budget" in x for x in trace["unknown"])


@pytest.mark.bundles
def test_i1_uniform_parameter_precedes_hidden_inputs(bundles):
    name = "Ivrii.conditional_ivrii"
    r = scan(INDEX["ivrii"].repo(bundles), roots=[name])
    row = r["ledger"]["rows"][0]
    assert {
        "Ivrii." + x
        for x in ("measuredLift", "mirrorRealization", "pathInput", "suspensionFormula")
    } <= set(row["producer_status"])
    tree = row["binder_tree"]["trees"][name]
    k = next(x for x in tree["nodes"] if x["names"] == ["k"])
    assert k["may_depend_on"] == ["d", "hd"]
    assert "SFinite" not in [v for n in tree["nodes"] for v in n["names"]]


@pytest.mark.bundles
def test_ajt_and_transport(bundles):
    p = parse_repo(INDEX["ajt"].repo(bundles))
    n = "AJTF7.SpecGate.spec_gate_alon_jaeger_tarsi_F7"
    assert "IsUnit M.det" in p.decls[n].type
    assert "AJTF7.alon_jaeger_tarsi_affine_prime_ge_7" in p.cone(n)
    q = parse_repo(bundles / "transport")
    assert "ChenLihWu.SpecGate.lift_theoremA" in q.cone("ChenLihWu.chen_lih_wu")
    assert (
        q.decls["ChenLihWu.chen_lih_wu"].type != q.decls["ChenLihWu.chen_lih_wu_connected_iff"].type
    )


def test_eta_reduced_alias_and_resolved_operator():
    t = Terms()
    t.record()
    t.decl("helper", t.lam("arg", t.app("R.vol_cut", t.self_ref)))
    t.decl("root", t.const("helper"))
    t.decl("ops", t.app("Nat.div", t.sort, t.sort))
    t.ir.finish()
    assert t.ir.trace("root")["result"] == ["arg.vol_cut"]
    sites = list(t.ir.operator_sites("ops", "value"))
    assert sites[0]["operator"] == "Nat.div" and sites[0]["guard"] == "unresolved"
