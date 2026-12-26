"""Source-only regression suite. No verifier, compiler, network or project execution."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
from urllib.parse import unquote

import pytest
from jsonschema import Draft4Validator, FormatChecker, ValidationError

from speccone.backends.software_bridge import build_ledger, scan, scan_source, to_html, to_sarif
from speccone.backends.software_bridge.__main__ import main
from speccone.backends.software_bridge.dafny_scanner import scan_source as dafny
from speccone.backends.software_bridge.lean_scanner import scan_source as lean
from speccone.backends.software_bridge.unified_ledger import digest
from speccone.backends.software_bridge.verus_scanner import scan_source as verus

HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures/software_bridge"

# Fixed expectations, independent of scanner output. Lines and Unicode columns are 1-based.
EXPECTED = {
    "sorting/Sort.dfy": ("DFY-T3", "StableSort", 10, 11, "Sorted(r)"),
    "sorting/Sort.lean": ("LEAN-T3", "stableSort_spec", 10, 5, "(stableSort xs).Pairwise byKey"),
    "sorting/sort.rs": ("VRS-T3", "stable_sort", 13, 13, "ordered(r@)"),
    "auth/Check.dfy": ("DFY-T1", "CheckKey", 3, 12, "0 <= presented"),
    "auth/Check.lean": ("LEAN-T1", "checkKey_sound", 6, 33, "presented ≠ expected"),
    "auth/check.rs": ("VRS-T1", "check_key", 7, 9, "expected != presented"),
    "consensus/Step.dfy": ("DFY-T0", "Step", 12, 8, "{:axiom}"),
    "consensus/Step.lean": ("LEAN-T2", "step_safe", 21, 36, "t.preserved"),
    "consensus/step.rs": ("VRS-T0", "step", 20, 9, "assume"),
    "ledger/Transfer.dfy": ("DFY-T3", "Transfer", 3, 11, "left >= 0 && right >= 0"),
    "ledger/Transfer.lean": (
        "LEAN-T3",
        "transfer_spec",
        6,
        5,
        "0 ≤ (transfer a b amount).1 ∧ 0 ≤ (transfer a b amount).2",
    ),
    "ledger/transfer.rs": ("VRS-T0", "transfer", 4, 1, "#[verifier::external_body]"),
}


@pytest.fixture(scope="module")
def ledger():
    return scan(FIXTURES)


def verify_span(raw, a):
    start, end = a["span_byte_start"], a["span_byte_end"]
    assert 0 <= start < end <= len(raw)
    assert raw[start:end].decode() == a["quote"]
    assert hashlib.sha256(raw).hexdigest() == a["sha256"]
    for i, key in ((start, ""), (end, "end_")):
        prefix = raw[:i].decode()
        assert prefix.count("\n") + 1 == a[key + "line"]
        assert 1 + len(prefix.rsplit("\n", 1)[-1]) == a[key + "column"]


@pytest.mark.parametrize("case", sorted(EXPECTED))
@pytest.mark.parametrize("variant", ["faithful", "drifted"])
def test_localization(case, variant, ledger):
    domain, file = case.split("/")
    name = f"{domain}/{variant}/{file}"
    data = (FIXTURES / name).read_bytes()
    report = scan_source(data, name)
    assert not report["diagnostics"]
    assert report["declarations"]
    for d in report["declarations"]:
        verify_span(data, d["anchor"])
        for c in d["clauses"]:
            verify_span(data, c)
    hits = report["findings"]
    assert hits == [f for f in ledger["findings"] if f["file"] == name]
    rule, root, line, column, fragment = EXPECTED[case]
    target = next(d for d in report["declarations"] if d["name"] == root)
    assert target["ensures"]
    assert (
        target["kind"]
        == {".lean": "theorem", ".dfy": "method", ".rs": "exec fn"}[Path(file).suffix]
    )
    if variant == "faithful":
        assert not hits
        assert target["has_body"]
    else:
        assert len(hits) == 1
        h = hits[0]
        assert (h["rule"], h["declaration"], h["line"], h["column"], h["quote"]) == EXPECTED[case]
        assert h["end_line"] == line and h["end_column"] == column + len(fragment)
        for span in [h] + h["related"]:
            verify_span(data, span)
        if domain == "auth" or rule == "LEAN-T2":
            assert len(h["related"]) == 1
        if domain == "sorting":
            assert h["evidence"]["missing"] == [
                "multiplicity preservation",
                "length preservation",
                "equal-key order",
            ]
    # No relative filename, directory or label is needed for a hit.
    anonymous = scan_source(data, "source" + Path(file).suffix)
    assert [(h["rule"], h["quote"]) for h in anonymous["findings"]] == [
        (h["rule"], h["quote"]) for h in hits
    ]


def test_matrix(ledger):
    names = {
        f"{k.split('/')[0]}/{v}/{k.split('/')[1]}"
        for k in EXPECTED
        for v in ("faithful", "drifted")
    }
    assert {str(p.relative_to(FIXTURES)) for p in FIXTURES.rglob("*") if p.is_file()} == names
    assert {x["file"] for x in ledger["files"]} == names
    assert not ledger["diagnostics"]
    assert ledger["summary"]["by_language"] == dict(dafny=8, lean=8, verus=8)
    assert ledger["summary"]["findings"] == 12
    assert sum(f["trust_block"] for f in ledger["findings"]) == 3
    assert sum(len(x["signals"]) for x in ledger["rows"]) == 12


def test_ledger_bindings(ledger):
    rows = ledger["rows"]
    assert ledger["schema"] == "lsa.ledger/2.0" and not ledger["release_enabled"]
    assert ledger["snapshot_id"] == digest(ledger["pins"])
    assert len(rows) == len({r["obligation_id"] for r in rows})
    assert ledger["row_digest"] == digest(rows)
    for r in rows:
        assert r["policy_inputs"]["evidence"] == "hint"
        assert r["contract_id"] == digest(r["contract"])
        assert r["receipts"] is None and r["unresolved"] and not r["independent_reviews"]
        assert r["reference_provenance"] == "unreviewed"
        blocked = any(f["trust_block"] for f in r["signals"])
        assert r["policy_rule"] == ("R0" if blocked else "R1")
        assert r["outcome"] == ("TRUST_BLOCK" if blocked else "REVIEW")
        assert r["artifact_trust"] == ("TRUST_BLOCK" if blocked else "NOT_CHECKED")
        assert r["type_digest"] is None and r["def_closure_digest"] is None
        assert r["artifact_anchor"]["quote"] == r["quote"]


def test_installed_speccone_contract(ledger):
    from speccone.canonical import POLICY, identity
    from speccone.canonical import digest as core_digest
    from speccone.contracts import Contract
    from speccone.ledger import claim_key, decide, release

    assert identity("snapshot_id", **ledger["pins"]) == ledger["snapshot_id"]
    assert core_digest(ledger["rows"]) == ledger["row_digest"]
    keys = {k for group in POLICY["groups"].values() for k in group}
    for row in ledger["rows"]:
        assert keys <= row.keys()
        a = row["artifact_anchor"]
        cid = claim_key(
            ledger["snapshot_id"],
            a["sha256"],
            a["span_byte_start"],
            a["span_byte_end"],
            row["quote"],
            row["clause_path"],
        )
        assert row["claim_id"] == cid
        contract = Contract(**row["contract"])
        assert contract.id == row["contract_id"]
        assert contract.obligation(cid) == row["obligation_id"]
        assert decide(row["policy_inputs"]) == (row["policy_rule"], row["outcome"])
    assert not release(ledger["rows"], [r["obligation_id"] for r in ledger["rows"]])


@pytest.fixture(scope="module")
def schema():
    data = (HERE / "schema/sarif-schema-2.1.0.json").read_bytes()
    assert (
        hashlib.sha256(data).hexdigest()
        == "c3b4bb2d6093897483348925aaa73af03b3e3f4bd4ca38cef26dcb4212a2682e"
    )
    model = json.loads(data)
    Draft4Validator.check_schema(model)
    return Draft4Validator(model, format_checker=FormatChecker())


def test_sarif_official_schema_and_links(ledger, schema):
    sarif = json.loads(json.dumps(to_sarif(ledger)))
    schema.validate(sarif)
    (run,) = sarif["runs"]
    assert run["columnKind"] == "unicodeCodePoints"
    results = run["results"]
    assert len(results) == len(ledger["findings"])
    assert {r["id"] for r in run["tool"]["driver"]["rules"]} == {r["ruleId"] for r in results}
    for original, result in zip(ledger["findings"], results, strict=True):
        assert result["ruleId"] == original["rule"]
        assert len(result.get("relatedLocations", [])) == len(original["related"])
        for x, y in zip(
            result["locations"] + result.get("relatedLocations", []),
            [original] + original["related"],
            strict=True,
        ):
            loc = x["physicalLocation"]
            assert unquote(loc["artifactLocation"]["uri"]) == y["file"]
            reg = loc["region"]
            assert (reg["startLine"], reg["startColumn"]) == (y["line"], y["column"])
            assert (reg["endLine"], reg["endColumn"]) == (y["end_line"], y["end_column"])
            assert reg["byteOffset"] == y["span_byte_start"]
            assert reg["byteLength"] == len(y["quote"].encode())
    # Negative control catches accidental replacement by a permissive shape check.
    broken = copy.deepcopy(sarif)
    broken["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"]["startLine"] = 0
    with pytest.raises(ValidationError):
        schema.validate(broken)


def test_dafny_declarations_and_frames():
    doc = dafny("""
trait Counter { method Read() returns (x: int) ensures x >= 0 }
class C {
  ghost var history: seq<int>
  var n: int
  ghost predicate OK() reads this { n >= 0 }
  function Value(): int reads {this} { n }
  lemma L(x: int) requires x > 1 ensures x > 0 {}
  method Inc() requires OK() modifies this ensures n == old(n) + 1 {
    var i := 0;
    while i < 1 invariant i <= 1 { i := i+1; }
    n := n+1;
  }
}
""")
    assert not doc["diagnostics"] and not doc["findings"]
    ds = {d["name"]: d for d in doc["declarations"]}
    assert {k: v["kind"] for k, v in ds.items()} == dict(
        Counter="trait",
        Read="method",
        C="class",
        history="var",
        OK="predicate",
        Value="function",
        L="lemma",
        Inc="method",
    )
    assert ds["OK"]["ghost"] and ds["history"]["ghost"]
    assert ds["Value"]["reads"] == ["{this}"] and ds["OK"]["reads"] == ["this"]
    assert ds["Inc"]["requires"] == ["OK()"] and ds["Inc"]["modifies"] == ["this"]
    assert ds["Inc"]["ensures"] == ["n == old(n) + 1"] and ds["Inc"]["invariant"] == ["i <= 1"]


def test_verus_boundaries():
    doc = verus("""
fn outside() { unsafe { f() } }
verus! {
  pub open spec fn s(a: int) -> int recommends a > 0, { a }
  proof fn witness(a: int) requires a > 2, ensures a > 0, {}
}
verus! {
  pub exec fn f<'a>(x: &'a u8) -> (r: u8) ensures r == *x, {
    let mut i = 0;
    while i < 10 invariant i <= 10, decreases 10 - i, { i += 1; }
    *x
  }
  fn ordinary() {}
}
""")
    assert not doc["findings"] and not doc["diagnostics"]
    a, b, c, d = doc["declarations"]
    assert [v["kind"] for v in (a, b, c, d)] == ["spec fn", "proof fn", "exec fn", "fn"]
    assert a["recommends"] == ["a > 0"] and not a["requires"]
    assert b["requires"] == ["a > 2"] and b["ensures"] == ["a > 0"]
    assert c["invariant"] == ["i <= 10"] and c["ensures"] == ["r == *x"]


@pytest.mark.parametrize(
    "src,token",
    [
        ("method {:axiom} M()", "axiom"),
        ("{:verify false} method M() {}", "verify"),
        ('method {:extern "foreign"} M() returns (r:int) ensures r > 0', "extern"),
        ("method {:assume} M() {}", "assume"),
        ("method M() { assume {:axiom} false; }", "assume"),
        ("method M() { expect false; assert false; }", "expect"),
    ],
)
def test_dafny_trust(src, token):
    (hit,) = dafny(src)["findings"]
    assert hit["rule"] == "DFY-T0" and hit["evidence"]["token"] == token
    assert hit["trust_block"] == (token not in {"expect", "extern"})
    assert hit["declaration"] == "M"


def test_dafny_trust_controls():
    assert not dafny("method {:extern} M() ensures true { assert true; expect true; }")["findings"]
    assert not dafny("method {:verify true} M() {}")["findings"]


@pytest.mark.parametrize(
    "site,token,block",
    [
        ("proof fn f() { admit(); }", "admit", True),
        ("proof fn f() { assume(false); }", "assume", True),
        ("#[verifier::external_body] pub fn f() {}", "external_body", True),
        ("#[verifier::external] fn f() {}", "external", False),
        (
            "#[ verifier :: exec_allows_no_decreases_clause ] fn f() {}",
            "exec_allows_no_decreases_clause",
            False,
        ),
        ("pub unsafe fn f() {}", "unsafe", False),
        ("fn f() { unsafe { bar(); } }", "unsafe", False),
        ("axiom fn f();", "axiom", True),
        ("#[verus::trusted] proof fn f() {}", "trusted", False),
    ],
)
def test_verus_trust(site, token, block):
    (hit,) = verus("verus! { " + site + " }")["findings"]
    assert hit["rule"] == "VRS-T0" and hit["evidence"]["token"] == token
    assert hit["declaration"] == "f" and hit["trust_block"] is block


def test_file_level_attribute_is_not_lost(schema):
    result = build_ledger([verus("#![verus::trusted]\nverus! { fn f() {} }")])
    assert result["findings"][0]["declaration"] == "<file>"
    assert sum(len(x["signals"]) for x in result["rows"]) == 1
    schema.validate(to_sarif(result))


@pytest.mark.parametrize(
    "source",
    [
        "axiom bad : False",
        "theorem ok : True := by sorry",
        "theorem ok : True := by admit",
        "unsafe def x : Nat := 1",
    ],
)
def test_lean_trust(source):
    (hit,) = lean(source)["findings"]
    assert hit["rule"] == "LEAN-T0"


def wrap(lang, pre, post="true", name="f"):
    if lang == "dfy":
        return dafny(f"method {name}(x:int,y:int) requires {pre} ensures {post} {{}}")
    return verus(f"verus! {{ proof fn {name}(x:int,y:int) requires {pre}, ensures {post}, {{}} }}")


@pytest.mark.parametrize("lang", ["dfy", "rs"])
@pytest.mark.parametrize(
    "guard",
    [
        "false",
        "(false)",
        "x < 0 && x > 0",
        "x == y && y != x",
        "x > -1 && x <= -1",
        "x == 4 && x != 4",
        "x == 1 && x == 2",
        "0 <= x && x <= 0 && x != 0",
        "x < y && x >= y",
        "x != x",
        "3 < 1",
        "x == true && x == false",
        "Good(x) && !Good(x)",
        "(x < 1) && (x >= 1)",
    ],
)
def test_contradictions(lang, guard):
    (hit,) = wrap(lang, guard)["findings"]
    assert hit["rule"].endswith("-T1")


@pytest.mark.parametrize("lang", ["dfy", "rs"])
@pytest.mark.parametrize(
    "guard",
    [
        "x < 0 || x > 0",
        "x < 0 ==> x > 0",
        "x <= 0 && x >= 0",
        "x == y && x != 1",
        "false || true",
        "x < 0 && y > 0",
        "x == 2 && x != -2",
        "x > 0 && (x < 0 || x > 2)",
        "x > 0 && x < 1",
        "P(x) && !P(y)",
    ],
)
def test_no_overreach(lang, guard):
    assert not wrap(lang, guard)["findings"]


@pytest.mark.parametrize("lang", ["dfy", "rs"])
def test_repeated_predicate(lang):
    (hit,) = wrap(lang, "(Good(x))", "Good( /* detail */ x )")["findings"]
    assert hit["rule"].endswith("-T2") and hit["related"][0]["quote"] == "Good( /* detail */ x )"
    assert not wrap(lang, 'Good("a")', 'Good("b")')["findings"]
    assert not wrap(lang, "Good(x)", "Good(y)")["findings"]


@pytest.mark.parametrize("lang", ["dfy", "rs"])
@pytest.mark.parametrize(
    "name,post",
    [
        ("Step", "s.counter >= 0"),
        ("authenticate", "true"),
        ("push", "v.len() > 0"),
        ("transfer", "oldSupply == oldSupply"),
        ("sort", "Sorted(r) && multiset(r) == multiset(r)"),
        ("stableSort", "Sorted(stableSort(x)) && Permutation(stableSort(x),x)"),
    ],
)
def test_weak_frames(lang, name, post):
    (hit,) = wrap(lang, "true", post, name)["findings"]
    assert hit["rule"].endswith("-T3")
    if name == "stableSort":
        assert hit["evidence"]["missing"] == ["equal-key order"]


def test_missing_post_anchors_identifier():
    (hit,) = dafny("method Step() modifies this {}")["findings"]
    assert hit["quote"] == "Step" and hit["evidence"]["anchor"] == "declaration name"


@pytest.mark.parametrize(
    "text",
    [
        "ghost method ModelOnly(x: int) ensures x == x {}",
        "ghost predicate Detached() { true }",
        "method F(ghost ok:bool) returns (r:int) ensures ok {r := 0;}",
        "class A { ghost var g:bool method F() returns (r:int) ensures g {r := 0;} }",
    ],
)
def test_ghost_detachment(text):
    (hit,) = dafny(text)["findings"]
    assert hit["rule"] == "DFY-T4"


@pytest.mark.parametrize(
    "lang,source",
    [
        (
            "dfy",
            r"""// {:verify false} method Decoy() {}
    /* outer /* {:axiom} */ assume false; */
    method M() {
      print "escaped \" assume {:axiom} false; }";
      print @"verbatim "" expect false; {"; print '}';
    }""",
        ),
        (
            "rs",
            r"""// verus! { fn bad() { admit(); } }
    verus! { fn f<'a>(s: &'a str) {
       /* outer /* unsafe */ #[verifier::external_body] */
       let _ = r###"a "## assume(false); }"###;
       let _ = br#"unsafe { admit(); }"#;
       let _ = "quoted \" unsafe"; let _ = b'}';
       let r#unsafe = true;
    } }""",
        ),
        (
            "lean",
            r"""/- /- sorry -/ axiom bad : False -/
def msg := "sorry \" unsafe axiom"
def «sorry» := 2
theorem t : True := by trivial -- sorry
""",
        ),
    ],
)
def test_lexical_decoys(lang, source):
    doc = scan_source(source, "a." + lang)
    assert doc["declarations"] and not doc["findings"] and not doc["diagnostics"]


def test_unicode_crlf_and_literals(schema):
    data = '\ufeff// 显式记录\r\nmethod M() { print "💡"; assume false; }\r\n'.encode()
    doc = dafny(data, "résumé #1/示例%.dfy")
    (f,) = doc["findings"]
    verify_span(data, f)
    assert f["line"] == 2 and f["column"] == 25
    assert f["span_byte_start"] == data.index(b"assume")
    result = to_sarif(build_ledger([doc]))
    schema.validate(result)
    loc = result["runs"][0]["results"][0]["locations"][0]["physicalLocation"]
    assert unquote(loc["artifactLocation"]["uri"]) == doc["file"]
    assert "%23" in loc["artifactLocation"]["uri"] and "%25" in loc["artifactLocation"]["uri"]


@pytest.mark.parametrize(
    "name,source",
    [
        ("a.rs", "fn not_verus() { }"),
        ("a.rs", "verus! { fn f() {"),
        ("a.dfy", 'method M() { print "oops; }'),
        ("a.dfy", "method M() requires {}"),
        ("a.dfy", "method M() {} /* open"),
        ("a.lean", "theorem foo : True := by /- open"),
        ("a.lean", "-- no declarations"),
    ],
)
def test_gaps_do_not_pass_silently(name, source, schema):
    doc = scan_source(source, name)
    assert doc["diagnostics"]
    label = build_ledger([doc])
    run = to_sarif(label)
    schema.validate(run)
    assert not run["runs"][0]["invocations"][0]["executionSuccessful"]
    assert "Coverage gaps" in to_html(label)


def test_untrusted_report_and_empty_results(schema):
    payload = "<script>alert(1)</script>"
    data = dafny('method M() ensures "' + payload + '" != "" {}', "<img src=x>.dfy")
    label = build_ledger([data])
    html = to_html(label)
    assert payload not in html and "&lt;script&gt;" in html
    assert "<img" not in html and "&lt;img" in html and "default-src 'none'" in html
    assert not label["findings"] and "still require review" in html
    schema.validate(to_sarif(label))


def test_byte_pins_and_reproducibility():
    x = dafny("method F() {}", "a.dfy")
    y = lean("theorem t : True := by trivial", "x.lean")
    z = dafny("method F() {}\n", "a.dfy")
    assert build_ledger([x, y]) == build_ledger([y, x])
    assert build_ledger([x])["snapshot_id"] != build_ledger([z])["snapshot_id"]
    with pytest.raises(ValueError, match="duplicate"):
        build_ledger([x, x])
    with pytest.raises(ValueError, match="empty"):
        build_ledger([])


@pytest.mark.parametrize(
    "bad",
    [
        "../out.dfy",
        "/absolute.rs",
        "a/../foo.lean",
        "C:/bad.dfy",
        "a\\evil.dfy",
        "a\nb.rs",
        "bad.py",
    ],
)
def test_source_boundaries(bad):
    with pytest.raises(ValueError):
        scan_source("", bad)


def test_refuse_symlink_and_size(tmp_path):
    p = tmp_path / "s.dfy"
    p.write_bytes(b"method F() {}")
    link = tmp_path / "alias.dfy"
    link.symlink_to(p)
    with pytest.raises(ValueError):
        scan(link)
    with pytest.raises(ValueError):
        scan(tmp_path)
    with pytest.raises(ValueError):
        scan_source(b"x" * ((4 << 20) + 1), "big.dfy")
    with pytest.raises(ValueError):
        scan_source(b"\xff", "bad.dfy")


def test_offline_and_exit_codes(capsys, tmp_path, monkeypatch, schema):
    def forbidden(*args, **kwargs):
        pytest.fail("external operation")

    monkeypatch.setattr("subprocess.Popen", forbidden)
    monkeypatch.setattr("socket.socket", forbidden)
    root = str(FIXTURES)
    assert main([root, "--format", "sarif", "--fail-on", "trust"]) == 1
    schema.validate(json.loads(capsys.readouterr().out))
    assert main([root, "--format", "html"]) == 0
    html = capsys.readouterr().out
    assert "Proof / Verification Nutrition Label" in html and "t.preserved" in html
    assert root not in html
    assert main([root + "/sorting/drifted", "--fail-on", "trust"]) == 0
    assert json.loads(capsys.readouterr().out)["release_enabled"] is False
    assert main([root + "/sorting/drifted", "--fail-on", "warning"]) == 1
    capsys.readouterr()
    assert main([root + "/sorting/faithful", "--fail-on", "warning"]) == 0
    capsys.readouterr()
    assert main([str(tmp_path)]) == 2
    assert "empty" in capsys.readouterr().err
    (tmp_path / "bad.rs").write_text("verus! {")
    assert main([str(tmp_path)]) == 2
    assert json.loads(capsys.readouterr().out)["diagnostics"]


def test_explicit_limits_are_preserved():
    # A plausible predicate name can hide a tautology. Static silence is not acceptance.
    report = dafny(
        "predicate Permutation(x:int,y:int) { true }\n"
        "method Sort(x:int) returns (r:int) ensures Sorted(r) && Permutation(r,x) {r:=0;}"
    )
    assert not report["findings"]
    led = build_ledger([report])
    assert all(r["outcome"] == "REVIEW" for r in led["rows"])
    assert not led["release_enabled"]


@pytest.mark.parametrize(
    "filename,before,after,expected",
    [
        (
            "f.dfy",
            "method F(x:int) modifies this ensures Good(x) {}",
            "method F(x:int) modifies this, a {}",
            {("removed", "modifies"), ("added", "modifies"), ("removed", "ensures")},
        ),
        (
            "f.rs",
            "verus! { fn f(x:u8) ensures x < 10, {} }",
            "verus! { fn f(x:u8) requires x < 10, {} }",
            {("removed", "ensures"), ("added", "requires")},
        ),
        (
            "f.lean",
            "theorem f (n : Nat) : n = n := rfl",
            "theorem f (n : Nat) : True := by trivial",
            {("removed", "ensures")},
        ),
    ],
)
def test_arbitrary_contract_drift(filename, before, after, expected, schema):
    source = scan_source(after, filename)
    old = scan_source(before, filename)
    assert not source["findings"]
    result = build_ledger([source], baseline=[old])
    (hit,) = result["findings"]
    assert hit["origin"] == "source_diff"
    assert hit["rule"].endswith("T3") and not hit["trust_block"]
    assert {(x["change"], x["source"]["kind"]) for x in hit["evidence"]["changes"]} == expected
    assert result["pins"]["doc_manifest_hash"] == digest({filename: old["sha256"]})
    assert result["snapshot_id"] != build_ledger([source])["snapshot_id"]
    assert not source["findings"]
    verify_span(after.encode(), hit)
    for c in hit["evidence"]["changes"]:
        verify_span((before if c["change"] == "removed" else after).encode(), c["source"])
    schema.validate(to_sarif(result))
    assert "Baseline · removed" in to_html(result)


def test_baseline_cli_and_formatting(tmp_path, capsys):
    before, after = tmp_path / "before", tmp_path / "after"
    before.mkdir()
    after.mkdir()
    (before / "m.dfy").write_text("method F() ensures Valid(5) {}")
    (after / "m.dfy").write_text("method F( )  ensures Valid( /* stripped */ 5 ) {}")
    args = [str(after), "--baseline", str(before), "--fail-on", "warning"]
    assert main(args) == 0
    assert not json.loads(capsys.readouterr().out)["findings"]
    (after / "m.dfy").write_text("method F() {}")
    assert main(args) == 1
    assert json.loads(capsys.readouterr().out)["findings"][0]["quote"] == "F"
    (after / "m.dfy").write_text("method G() {}")
    assert main(args) == 2
    assert json.loads(capsys.readouterr().out)["diagnostics"]


def test_baseline_review_separate_from_native_status():
    a = dafny("method M() ensures Good(x) {}")
    b = dafny("class A { method M() {} } class B { method M() {} }")
    assert build_ledger([b], baseline=[a])["diagnostics"]
    assert build_ledger([a], baseline=[dafny("method F() {}", "other.dfy")])["diagnostics"]
    with pytest.raises(ValueError):
        build_ledger([b], baseline=[])


def test_auxiliary_proofs_are_not_full_contracts():
    report = lean(
        "theorem pairwise_mergeSort (xs : List Nat) :\n"
        "    (mergeSort xs).Pairwise le\n  | [] => by simp\n  | a::t => by simp\n"
        "theorem mergeSort_perm (xs : List Nat) : (mergeSort xs).Perm xs := by simp"
    )
    assert not report["findings"]
    assert report["declarations"][0]["ensures"] == ["(mergeSort xs).Pairwise le"]
    assert not report["declarations"][0]["requires"]
    report = verus(
        "verus! { proof fn lemma_push_length(x:int) ensures length(x) > 0, {} "
        "proof fn insert_ensures(a:Seq<int>, b:Seq<int>) ensures "
        "forall|i:int| 0 <= i < a.len() ==> b[i] == a[i], {} }"
    )
    assert not report["findings"]
    # A full contract on the same operation still attracts a missing-frame question.
    assert (
        verus("verus! { proof fn insert_spec() ensures true, {} }")["findings"][0]["rule"]
        == "VRS-T3"
    )


def test_verus_mixed_expressions_and_dafny_triggers():
    a = verus("verus! { fn f(x:int) requires Q(x,0), x < 0, x >= 0, ensures true, {} }")
    assert [f["rule"] for f in a["findings"]] == ["VRS-T1"]
    b = dafny("method M() requires {:label 7} false {}")
    assert [f["rule"] for f in b["findings"]] == ["DFY-T1"]


def test_baseline_does_not_compare_function_bodies():
    before = dafny("method M() returns (r:int) ensures r >= 0 { r := 1; }")
    after = dafny("method M() returns (r:int) ensures r >= 0 { r := 0; }")
    assert not build_ledger([after], baseline=[before])["findings"]


def test_lean_explicit_prop_and_implicit_arguments():
    d = lean("theorem project {P : Prop} (h : P) : P := h")
    (hit,) = d["findings"]
    assert hit["rule"] == "LEAN-T2"
    assert hit["quote"] == hit["related"][0]["quote"] == "P"
    assert not lean("theorem refl (n : Nat) : n = n := rfl")["findings"]


def test_reports_share_obligation_ids(ledger):
    round_trip = json.loads(json.dumps(ledger))
    sarif = to_sarif(round_trip)
    html = to_html(round_trip)
    rows = {r["obligation_id"]: r for r in ledger["rows"]}
    for result in sarif["runs"][0]["results"]:
        props = result["properties"]
        row = rows[props["obligationId"]]
        assert props["claimId"] == row["claim_id"]
        assert props["outcome"] == row["outcome"]
        assert props["declaration"] == row["root_name"]
        assert f'href="#row-{row["obligation_id"]}"' in html
        assert html.count(f'id="row-{row["obligation_id"]}"') == 1
