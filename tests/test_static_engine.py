from __future__ import annotations

import gzip
import io
import json
import tarfile

import pytest
from public_bundles import CASES, INDEX, corpus_root

from speccone.checks import Analyzer, scan
from speccone.cli import main
from speccone.cone import dossier
from speccone.export_ir import load_export
from speccone.latex_align import extract_claims
from speccone.parser import Project, mask, parse_repo, parse_source, tokenize
from speccone.sarif import sarif
from speccone.skeleton import quantifiers, risks


def analyze(src):
    return Analyzer(Project({"Main.lean": src})).run()


def hits(report, rule):
    return [f for f in report["findings"] if f["rule"] == rule]


def write_repo(tmp_path, files):
    for name, contents in files.items():
        dest = tmp_path / name
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_text(contents, encoding="utf-8")
    return tmp_path


def archive(file, files):
    with tarfile.open(file, "w:gz") as tar:
        for name, contents in files.items():
            data = contents.encode()
            entry = tarfile.TarInfo(name)
            entry.size = len(data)
            tar.addfile(entry, io.BytesIO(data))
    return file


DEMO = {
    "Pkg/Defs.lean": """namespace Pkg
def threshold : Nat := 10
structure Rule where
  x : Nat
  bound : threshold ≤ x
end Pkg
""",
    "Pkg/SpecGate.lean": """public import Pkg.Defs
namespace Pkg.SpecGate
def contract : Prop := ∀ h : Rule, threshold ≤ h.x
end Pkg.SpecGate
""",
    "Pkg/Proof.lean": """import Pkg.SpecGate
namespace Pkg
theorem helper : SpecGate.contract := by
  intro h
  exact h.bound
end Pkg
""",
    "Pkg/MainTheorem.lean": """import Pkg.Proof
namespace Pkg.MainTheorem
theorem registered : SpecGate.contract := helper
theorem registered_rfl : SpecGate.contract = (∀ h : Rule, threshold ≤ h.x) := rfl
end Pkg.MainTheorem
""",
    "Unrelated.lean": "namespace Other\nstructure Rule where\n  x : Nat\nend Other\n",
}


def test_lexer_positions_and_comments():
    s = r"""/- /- nested -/ sorry
axiom x : False -/
def s := "admit \" /- -- sorryAx"
def t := r##"unsafe "/- native_decide"##
def c := '"'
-- sorry
theorem ok : True := by trivial"""
    assert len(mask(s)) == len(s)
    assert mask(s).count("\n") == s.count("\n")
    tk = next(t for t in tokenize(s) if t.text == "ok")
    assert (tk.line, tk.column) == (7, 9)
    assert not hits(analyze(s), "S0")


@pytest.mark.parametrize("s", ["/- hi", 'def x := "oops', 'def x := r#"oops'])
def test_unclosed_text_fails_visibly(s):
    with pytest.raises(ValueError):
        mask(s)


def test_declaration_shapes_and_namespaces():
    m = parse_source("""public import Mathlib
namespace A.B
section
@[ext] structure Pair (α : Type) where
  new ::
  fst snd : α
  ok (n : Nat) : n ≤ n
  pred : Prop
  h : pred
  [inst : Inhabited α]
class Good (α : Type) where
  value : α
  bound : True
inductive Color
  | red
  | blue : Color
abbrev N := Nat
noncomputable def c : Color := .red
instance : Good Nat where
  value := 2
  bound := trivial
opaque other : Nat
axiom trust : False
end
namespace Deep
lemma t : True := trivial
end Deep
end A.B
theorem root : True := by trivial""")
    assert m.imports == ["Mathlib"]
    assert [d.kind for d in m.declarations] == [
        "structure",
        "class",
        "inductive",
        "abbrev",
        "def",
        "instance",
        "opaque",
        "axiom",
        "lemma",
        "theorem",
    ]
    pair = m.declarations[0]
    assert pair.name == "A.B.Pair"
    assert [(f.name, f.is_prop) for f in pair.fields] == [
        ("fst", False),
        ("snd", False),
        ("ok", True),
        ("pred", True),
        ("h", True),
        ("inst", False),
    ]
    assert pair.fields[2].binder == "(n : Nat)"
    assert pair.constructors == ["new"]
    assert m.declarations[2].constructors == ["red", "blue"]
    assert m.declarations[-2].name == "A.B.Deep.t"
    assert m.declarations[-1].name == "root"


def test_import_visibility_and_shadowing():
    p = Project(
        {
            "A.lean": "namespace A\ndef T := Nat\nprivate def hidden := 4\nend A",
            "B.lean": "namespace B\ndef T := Int\nend B",
            "Main.lean": "import A\nopen A\ntheorem main (n : T) : n = n := rfl",
        }
    )
    d = p.decls["main"]
    assert p.resolve(d, "T") == "A.T"
    assert p.resolve(d, "B.T") is None
    assert p.resolve(d, "A.hidden") is None
    assert d.type_deps == {"A.T"}
    assert p.resolve(d, "_root_.A.T") == "A.T"


def test_graph_imports_and_paired_readback(tmp_path):
    p = parse_repo(write_repo(tmp_path, DEMO))
    engine = Analyzer(p)
    report = engine.run()
    name = "Pkg.MainTheorem.registered"
    assert name in p.headlines
    assert p.cone(name) == {
        name,
        "Pkg.SpecGate.contract",
        "Pkg.Rule",
        "Pkg.threshold",
        "Pkg.helper",
    }
    assert p.cone(name, True) == p.cone(name) - {"Pkg.helper"}
    assert hits(report, "S1")[0]["declaration"] == "Pkg.Rule"
    finding = hits(report, "S2")[0]
    assert (finding["declaration"], finding["line"], finding["evidence"]["field_line"]) == (
        "Pkg.helper",
        5,
        5,
    )
    assert hits(report, "S3")[0]["severity"] == "note"
    data = dossier(engine, report, name, full=True)
    assert {x["name"] for x in data["declarations"]} == p.cone(name)
    assert not data["proof_bodies_omitted"]


def test_archives_have_same_scan(tmp_path):
    tar = archive(tmp_path / "src.tar.gz", DEMO)
    direct = write_repo(tmp_path / "src", DEMO)
    assert scan(tar) == scan(direct)
    assert not (tmp_path / "Pkg").exists()


def test_archive_safety_and_exclusions(tmp_path):
    with pytest.raises(ValueError, match="Unsafe"):
        parse_repo(archive(tmp_path / "bad.tar.gz", {"../escape.lean": "def bad := 0"}))
    repo = write_repo(
        tmp_path / "ok",
        {"Main.lean": "theorem ok : True := trivial", ".lake/Other.lean": "axiom oops : False"},
    )
    (repo / "link.lean").symlink_to(repo / ".lake/Other.lean")
    assert not hits(scan(repo), "S0")
    assert scan(repo)["files"] == 1


def test_hygiene():
    expression = """axiom localAx : False
@[implemented_by foo] unsafe def bad : False := sorryAx
@[extern "f"] partial def xx : Nat := xx
theorem proof : False := by
  sorry
  admit
  native_decide
  exact Lean.trustCompiler
  exact Lean.ofReduceBool"""
    assert {x["evidence"]["token"] for x in hits(analyze(expression), "S0")} == {
        "axiom",
        "implemented_by",
        "unsafe",
        "sorryAx",
        "extern",
        "partial",
        "sorry",
        "admit",
        "native_decide",
        "Lean.trustCompiler",
        "Lean.ofReduceBool",
    }


def test_junk_guards_and_definitions():
    bad = analyze(
        "def size (m n : Nat) := m / n + (m - n) + Nat.sub m n\n"
        "theorem out (s : Set Nat) : sInf s ≤ size 2 1 + sSup s := by decide"
    )
    assert {f["evidence"]["operation"] for f in hits(bad, "S0")} == {
        "/",
        "-",
        "Nat.sub",
        "sInf",
        "sSup",
    }
    good = analyze(
        "theorem bound (m n : Nat) (hn : n ≠ 0) (hle : n ≤ m) "
        "(s : Set Nat) (hs : s.Nonempty) (hb : BddAbove s) : "
        "m / n ≤ m - n + sSup s + m / 3 := by decide"
    )
    assert not hits(good, "S0")
    assert (
        hits(analyze("theorem zero (x : Nat) : x / 0 = 0 := by simp"), "S0")[0]["severity"]
        == "warning"
    )


@pytest.mark.parametrize(
    "producer",
    [
        "def exampleR : R := ⟨trivial⟩",
        "instance : Inhabited R := ⟨⟨trivial⟩⟩",
        "theorem valid : Nonempty R := ⟨⟨trivial⟩⟩",
        "def exampleR := R.mk trivial",
        "def exampleR : R where\n  ok := trivial",
    ],
)
def test_real_construction_prevents_s1(producer):
    result = analyze(
        f"structure R where\n  ok : True\n{producer}\ntheorem t (h : R) : True := h.ok"
    )
    assert not hits(result, "S1")
    assert hits(result, "S2")


@pytest.mark.parametrize("w", ["Unit", "PUnit", "Empty", "Fin 0", "Fin 1", "∅", "0", "1"])
def test_degenerate_values(w):
    result = analyze(f"theorem small : ∃ t : Type, True := ⟨{w}, trivial⟩")
    assert hits(result, "S6")[0]["evidence"]["values"] == [w]


def test_nonempty_only_degenerate_and_alias():
    report = analyze("""structure R where
  X : Type
abbrev A := R
def only : R where
  X := Unit
theorem trivialAlias (h : A) : True := trivial""")
    assert hits(report, "S1")[0]["evidence"]["candidates"] == 1
    assert hits(report, "S6")[0]["line"] == 5


def test_bare_arrow_hypothesis():
    r = analyze("structure R where\n  bound : True\ntheorem t : R → True := fun h => h.bound")
    assert hits(r, "S1") and hits(r, "S2")


def test_projection_requires_binder_and_proof_field():
    r = analyze("""structure R where
  x : Nat
  p : True
theorem t (h : R) : h.x = h.x := by rfl
theorem ordinary (h : R) : True := by simp [h.p]
theorem forwarded (h : R) : True := R.p h""")
    assert [x["declaration"] for x in hits(r, "S2")] == ["forwarded"]


@pytest.mark.parametrize("proof", ["rfl", "by exact rfl", "Iff.rfl", "Eq.refl _"])
def test_readbacks(proof):
    r = analyze(f"def Ungrounded : Prop := True\ntheorem out : Ungrounded = True := {proof}")
    assert hits(r, "S3")[0]["severity"] == "warning"


def test_domain_and_ratio():
    r = analyze(
        "structure Profile where\n  d : Nat\ntheorem convexBodyBound (p : Profile) : True := trivial"
    )
    assert hits(r, "S4")[0]["evidence"]["domain"] == "convex geometry"
    g = r["headlines"]["convexBodyBound"]["grounding"]
    assert g["direct"]["local"] == ["Profile"]
    assert "Nat" in g["expanded"]["canonical"]
    assert not hits(
        analyze("theorem convexBodyBound (s : Set ℝ) (h : Convex ℝ s) : True := trivial"), "S4"
    )


def test_independent_branches_and_causality():
    t = quantifiers("(∀ f : Nat, True) ∧ (∃ alg : Nat, ∀ f : Nat, True)")
    assert not list(risks(t))
    assert [n["parent"] for n in t["nodes"]] == [None, None, 1]
    t = quantifiers("∀ (f : Nat → Nat) (g : Nat), ∃ xSeq : Nat, ∀ z, True")
    assert list(risks(t)) == [(0, ["f", "g"], ["xSeq"])]
    r = analyze("theorem strategy (f : Nat → Nat) : ∃ w : Nat, f 0 = w := ⟨f 0, rfl⟩")
    assert hits(r, "S5")[0]["evidence"]["inputs"] == ["f"]


def test_tex_lines_and_coverage(tmp_path):
    tex = r"""% \begin{lemma}phoney\end{lemma}
\begin{theorem}[Main bound]\label{thm:main_bound}
For every convex body $K$, \% \exists w .
\end{theorem}
\begin{verbatim}\begin{lemma}dummy\end{lemma}\end{verbatim}
\begin{proposition*}\label{prop:absent} X\end{proposition*}
\begin{corollary}Y\end{corollary}
\begin{lemma}\label{lem:read} X\end{lemma}"""
    claims = extract_claims(tex)
    assert len(claims) == 4
    c = claims[0]
    assert (c["start_line"], c["end_line"], c["title"]) == (2, 4, "Main bound")
    assert c["keywords"] == ["body", "bound", "convex"] and c["quantifiers"] == ["∀", "∃"]
    path = write_repo(
        tmp_path,
        {
            "main.tex": tex,
            "Main.lean": "theorem main_bound : True := trivial\nlemma read : True = True := rfl",
        },
    )
    r = scan(path, tex=path / "main.tex")
    assert [c["status"] for c in r["coverage"]] == [
        "name_match",
        "unmatched",
        "unmatched",
        "readback_only",
    ]
    assert len(hits(r, "unresolved_mapping")) == 3
    with pytest.raises(ValueError):
        extract_claims(r"\begin{lemma}unclosed")


def test_cli_formats(tmp_path, capsys):
    repo = write_repo(tmp_path / "repo", DEMO)
    out = tmp_path / "cones"
    assert main(["scan", str(repo), "--cone-out", str(out)]) == 0
    r = json.loads(capsys.readouterr().out)
    assert r["mode"] == "source" and r["risk_score"] == 35
    assert r == scan(repo)
    index = json.loads((out / "index.json").read_text())
    for stem in index.values():
        assert (out / (stem + ".md")).is_file()
        data = json.loads((out / (stem + ".json")).read_text())
        assert "Pkg.Rule" in data["semantic_closure"]
    main(["scan", str(repo), "--format", "sarif"])
    parsed = json.loads(capsys.readouterr().out)
    assert parsed == sarif(r) and parsed["version"] == "2.1.0"
    assert all(
        item["locations"][0]["physicalLocation"]["region"]["startLine"] >= 1
        for item in parsed["runs"][0]["results"]
    )
    main(["scan", str(repo), "--format", "md"])
    assert "Pkg.helper" in capsys.readouterr().out
    with pytest.raises(SystemExit) as info:
        main(["scan", str(repo), "--export", str(tmp_path / "missing.ndjson")])
    assert info.value.code == 2


def export_rows():
    # Minimal graph fixture exercises the format. It is deliberately not a proof object.
    yield {"meta": {"format": {"version": "3.1.0"}, "exporter": {"name": "lean4export"}}}
    for i, (pre, suffix) in enumerate(
        [
            (0, "R"),
            (1, "mk"),
            (0, "custom"),
            (0, "False"),
            (4, "elim"),
            (0, "absurd"),
            (0, "main"),
            (1, "rec"),
            (0, "x"),
            (0, "wrapper"),
        ],
        1,
    ):
        yield {"in": i, "str": {"pre": pre, "str": suffix}}
    yield {"in": 11, "num": {"pre": 9, "i": 3}}
    yield {"il": 1, "succ": 0}
    yield {"ie": 0, "sort": 0}
    yield {"ie": 1, "const": {"name": 1, "us": [1]}}
    yield {"ie": 2, "const": {"name": 3, "us": []}}
    yield {"ie": 3, "const": {"name": 5, "us": []}}
    yield {"ie": 4, "const": {"name": 6, "us": []}}
    yield {"ie": 5, "bvar": 0}
    yield {"ie": 6, "proj": {"idx": 0, "struct": 5, "typeName": 1}}
    yield {"ie": 7, "app": {"fn": 3, "arg": 2}}
    yield {"ie": 8, "app": {"fn": 4, "arg": 7}}
    yield {"ie": 9, "letE": {"name": 9, "value": 8, "type": 0, "body": 6, "nondep": True}}
    yield {"ie": 10, "lam": {"name": 9, "type": 1, "body": 9, "binderInfo": "default"}}
    yield {"ie": 11, "forallE": {"name": 9, "type": 1, "body": 0, "binderInfo": "implicit"}}
    yield {"ie": 12, "mdata": {"expr": 10, "data": {}}}
    yield {"ie": 13, "natVal": "0"}
    yield {"ie": 14, "strVal": "string"}
    yield {"ie": 15, "const": {"name": 7, "us": []}}
    yield {
        "inductive": {
            "types": [{"name": 1, "type": 0, "ctors": [2]}],
            "ctors": [{"name": 2, "type": 1, "induct": 1}],
            "recs": [{"name": 8, "type": 1, "rules": [{"rhs": 2, "ctor": 2}]}],
        }
    }
    yield {"axiom": {"name": 3, "type": 0}}
    yield {"opaque": {"name": 5, "type": 0, "value": 13}}
    yield {"def": {"name": 6, "type": 0, "value": 14, "safety": "safe"}}
    yield {"thm": {"name": 7, "type": 11, "value": 12}}
    yield {"thm": {"name": 10, "type": 11, "value": 15}}


@pytest.mark.parametrize("zipped", [False, True])
def test_ir_structure_and_cli(tmp_path, zipped, capsys):
    file = tmp_path / ("data.ndjson.gz" if zipped else "data.ndjson")
    data = "\n".join(json.dumps(x) for x in export_rows()).encode()
    file.write_bytes(gzip.compress(data) if zipped else data)
    ir = load_export(file)
    assert len(ir.tags) == 16 and ir.names[11] == "x.3"
    assert ir.expr(1)["us"] == [1]
    assert ir.expr(11)["binderInfo"] == "implicit"
    assert ir.expr(10)["name"] == "x"
    assert ir.expr(14)["value"] == "string"
    assert ir.refs("R.rec", "value") == {"custom"}
    audit = ir.audit("main")
    assert audit["status"] == "present" and audit["axioms"] == ["custom"]
    assert audit["projections"] == [
        {"ie": 6, "kind": "proj", "idx": 0, "struct": 5, "typeName": "R"}
    ]
    assert audit["direct_eliminators"] == ["False.elim", "absurd"]
    assert ir.audit("wrapper")["axioms"] == ["custom"]
    assert ir.audit("absent") == {"status": "absent"}
    assert ir.dependencies("wrapper", "type") == {"wrapper", "R"}
    assert ir.dependencies("wrapper", "semantic") == {"wrapper", "R", "R.mk"}
    assert "main" in ir.dependencies("wrapper")
    write_repo(
        tmp_path,
        {
            "Main.lean": "structure R where\n  proof : True\ntheorem main (x : R) : True := trivial\n"
            "theorem nope : True := trivial"
        },
    )
    main(["scan", str(tmp_path), "--export", str(file)])
    r = json.loads(capsys.readouterr().out)
    assert r["mode"] == "kernel+source" and r["diagnostics"]
    assert hits(r, "S2")[0]["evidence"]["projection"]["idx"] == 0
    assert hits(r, "S0")[0]["evidence"]["constants"] == ["custom"]


@pytest.mark.parametrize(
    "bad",
    [
        "",
        "not-json",
        '{"meta":{"format":{"version":"2"}}}',
        '{"meta":{"format":{"version":"3.1.0"}}}\n{"ie":0,"app":{"fn":0,"arg":0}}',
        '{"meta":{"format":{"version":"3.1.0"}}}\n{"ie":9,"sort":0}',
    ],
)
def test_bad_exports_fail_closed(tmp_path, bad):
    file = tmp_path / "bad.ndjson"
    file.write_text(bad)
    with pytest.raises(ValueError):
        load_export(file)
    assert load_export(None) is None


@pytest.fixture(scope="session")
def corpus():
    base = corpus_root()
    if base is None:
        pytest.skip("Set LEAN_BUNDLE_ROOT to the read-only calibration collection")
    return base


@pytest.mark.bundles
@pytest.mark.parametrize("case", CASES, ids=[c.key for c in CASES])
def test_real_repo(case, corpus):
    p = parse_repo(case.repo(corpus))
    engine = Analyzer(p)
    r = engine.run()
    assert r["files"] >= 2 and r["declarations"] >= 20 and r["headlines"]
    assert all(name in p.decls for name in r["headlines"])
    assert all(x["line"] >= 1 for x in r["findings"])
    assert 0 <= r["risk_score"] <= 100
    assert not [x for x in hits(r, "S0") if x["severity"] == "error"]
    assert len(sarif(r)["runs"][0]["results"]) == len(r["findings"])
    if case.key == "smooth":
        assert any(x["declaration"].endswith(".SingleBatchCutRule") for x in hits(r, "S1"))
        assert any("R.vol_cut" in x["message"] and x["line"] == 1474 for x in hits(r, "S2"))
        assert {"w", "xSeq"} <= {v for x in hits(r, "S5") for v in x["evidence"]["witnesses"]}
        assert any("Unit" in x["evidence"]["values"] for x in hits(r, "S6"))
        assert any("widthLowerProfile" in x["message"] for x in hits(r, "S6"))
        data = dossier(engine, r, "SmoothParallelV400.MainTheorem.propVolumeLowerAndUpper")
        source = "\n".join(x["source"] for x in data["declarations"])
        assert all(
            word in source
            for word in [
                "R.vol_cut",
                "structure SingleBatchCutRule",
                "def propVolumeLowerAndUpperStmt",
            ]
        )
    elif case.key == "outer":
        assert r["files"] == 14
        assert any("GS.invariant_is_const" in x["message"] for x in hits(r, "S2"))
        assert any("FP.nonempty_reduced_contra" in x["message"] for x in hits(r, "S2"))
        assert any("FP.empty_reduced_forces" in x["message"] for x in hits(r, "S2"))
    elif case.key == "minkowski":
        assert any("cfg.hfin_E_le" in x["message"] for x in hits(r, "S2"))
        assert any(x["declaration"].endswith(".theorem11NoOpenFamily") for x in hits(r, "S4"))
        assert any(
            x["declaration"].endswith(".OpenFamilyGeometricHypotheses") for x in hits(r, "S1")
        )
    elif case.key == "wahl":
        assert {"Wahl.Theorem11_spec", "Wahl.EveryModel_spec"} <= {
            f["declaration"] for f in hits(r, "S3") if f["severity"] == "note"
        }
    elif case.key in {"hermite", "ajt", "ivrii", "sharp"}:
        assert not [x for x in r["findings"] if x["severity"] != "note"]


@pytest.mark.kernel
def test_real_export(corpus):
    repo = INDEX["ajt"].repo(corpus)
    report = scan(repo, export=repo / "ajtf7_export.ndjson.gz")
    assert report["export"]["expressions"] == 4290126
    assert report["export"]["declarations"] == 26088
    assert len(report["headlines"]) == 20
    for x in report["headlines"].values():
        assert x["kernel"]["status"] == "present" and x["kernel"]["kind"] == "thm"
        assert x["kernel"]["nonstandard_axioms"] == []
    assert not report["diagnostics"]


def test_inheritance_prop_parameters_and_absolute_values():
    p = Project(
        {
            "Main.lean": """structure R (P : Prop) where
  h : P
class Child extends R True where
  value : Nat
theorem forwarded (x : Child) : True := x.h
theorem absolute (x : Int) : |x| ≥ 0 := by simp
"""
        }
    )
    assert p.decls["R"].fields[0].is_prop
    assert p.decls["absolute"].type == "|x| ≥ 0"
    assert p.decls["Child"].parents == ("R",)
    assert hits(Analyzer(p).run(), "S2")[0]["evidence"]["field_owner"] == "R"


def test_section_method_and_scoped_open():
    p = Project(
        {
            "Lib.lean": """namespace A
structure Record where
  x : Nat
variable (r : Record)
def Record.OK : Prop := r.x = r.x
def Predicate : Prop := True
end A""",
            "Main.lean": """import Lib
open A in
theorem one (r : Record) : r.OK := rfl
theorem two : A.Predicate := trivial""",
        }
    )
    assert p.resolve(p.decls["two"], "Predicate") is None
    assert {"A.Record.OK", "A.Record"} <= p.cone("one", True)
    assert "Record" in p.section_context(p.decls["A.Record.OK"])


def test_explicit_tex_reference(tmp_path):
    write_repo(
        tmp_path,
        {
            "Book.lean": "namespace N\ntheorem lemmaFoo : True := trivial\nend N",
            "paper/main.tex": r"\begin{theorem}\label{thm:other}\lean{N.lemmaFoo}\end{theorem}",
        },
    )
    report = scan(tmp_path, tex="paper/main.tex")
    assert report["coverage"][0]["file"] == "paper/main.tex"
    assert report["coverage"][0]["match_basis"] == "explicit_reference"
    assert not hits(report, "unresolved_mapping")


def test_sibling_branches_have_no_spurious_dependencies():
    r = analyze("""def Contract : Prop := (∀ f : Nat, f = f) ∧ (∃ w : Nat, w = w)
theorem root : Contract := ⟨fun _ => rfl, ⟨4, rfl⟩⟩""")
    assert not hits(r, "S5")
    assert not hits(r, "S6")


def test_conditional_input_is_not_construction():
    r = analyze("""class R where
  good : True
def identityR (x : R) : R := x
theorem out [h : R] : True := h.good""")
    assert hits(r, "S1") and hits(r, "S2")


def test_archive_only_directory(tmp_path):
    archive(tmp_path / "reply.tar.gz", DEMO)
    assert len(parse_repo(tmp_path).modules) == len(DEMO)


def test_ir_opaque_projection_head(tmp_path):
    data = [*export_rows()]
    path = tmp_path / "test.ndjson"
    path.write_text("\n".join(map(json.dumps, data)))
    ir = load_export(path)
    assert ir.record_hypotheses("main", {"R"}) == {"R"}
    assert ir.head(7) == ("False.elim", [2])
    assert ir.audit("wrapper")["transitive_eliminators"] == ["False.elim", "absurd"]


def test_numbered_gate_hints_are_separate_from_name_matches(tmp_path):
    tex = r"""\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\section{Start}
\begin{theorem}\label{thm:thing}A\end{theorem}
\begin{lemma}\label{lem:missing}B\end{lemma}
\appendix
\section{More}
\begin{lemma}\label{lem:extra}C\end{lemma}"""
    lean = """/-- Gate 01 (Theorem 1.1): Assumed statement. -/
def Spec : Prop := 1 ≤ 2
theorem proved : Spec := by decide
/-- Lemma 1.2 only has a readback. -/
def NoProof : Prop := True
theorem alias_check : NoProof = True := rfl"""
    write_repo(tmp_path, {"Main.lean": lean, "paper.tex": tex})
    r = scan(tmp_path, tex=tmp_path / "paper.tex")
    assert [c["number_hint"] for c in r["coverage"]] == ["1.1", "1.2", "A.1"]
    assert [c["status"] for c in r["coverage"]] == [
        "documented_candidate",
        "unmatched",
        "unmatched",
    ]
    assert r["coverage"][0]["candidates"] == ["proved"]
    assert len([f for f in hits(r, "unresolved_mapping") if f["severity"] == "warning"]) == 2


@pytest.mark.bundles
@pytest.mark.parametrize("case,count,unmatched", [("brown", 20, 7), ("sharp", 12, 0)])
def test_real_tex_alignment(case, count, unmatched, corpus):
    repo = INDEX[case].repo(corpus)
    r = scan(repo, tex=repo / "paper/main.tex")
    assert len(r["coverage"]) == count
    assert len([c for c in r["coverage"] if c["status"] == "unmatched"]) == unmatched
    assert all(
        c["start_line"] <= c["end_line"] and c["file"] == "paper/main.tex" for c in r["coverage"]
    )
    if case == "brown":
        target = next(c for c in r["coverage"] if c["label"] == "prop:boundary")
        assert target["number_hint"] == "3.5" and target["start_line"] == 615
        assert target["status"] == "documented_candidate"
