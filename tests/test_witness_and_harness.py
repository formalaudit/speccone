"""Offline regressions. Never invoke Lean, hosted inference or GitHub."""

from __future__ import annotations

import hashlib
import itertools
import json
import os
import subprocess
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

import jsonschema
import pytest

from speccone.badge import badge
from speccone.eval.baselines import SYSTEMS, kernel_only, run
from speccone.eval.eval_harness import archived_kernel, evaluate, load_manifest, score
from speccone.eval.junk import lint
from speccone.eval.metrics import aggregate, bootstrap, pareto, receipt_key
from speccone.html_report import render
from speccone.neurosymbolic.backends import Hosted, LocalCLI, Replay, Reply
from speccone.neurosymbolic.probes import finite_separation, proposals
from speccone.neurosymbolic.protocol import (
    SCHEMAS,
    Invalid,
    canonical,
    decode,
    digest,
    generate_example,
    request,
    validate,
    validate_lean,
)
from speccone.neurosymbolic.witness_engine import Budget, Dossier, WitnessEngine
from speccone.neurosymbolic.worked import ROOT, demo, fixture, records, replay

BASE = Path(__file__).resolve().parents[1]
DATA = BASE / "tests/fixtures"


def read(name):
    return decode((DATA / name).read_text(encoding="utf-8"))


@pytest.fixture(autouse=True)
def offline(monkeypatch):
    def no_network(*args, **kwargs):
        pytest.fail("unexpected network call")

    monkeypatch.setattr("urllib.request.urlopen", no_network)


@pytest.mark.parametrize("record", records(), ids=lambda r: r["key"])
def test_worked_examples(record):
    d, script = fixture(record)
    for stage, obj in script:
        jsonschema.Draft202012Validator.check_schema(SCHEMAS[stage])
        jsonschema.validate(obj, SCHEMAS[stage])
        validate(obj, SCHEMAS[stage])
    result, tape = replay(record)
    assert result == WitnessEngine(Replay(tape)).audit(d)
    assert result["tags"] == record["tags"]
    assert len(record["record_sha256"]) == 64
    assert all(len(n["file_sha256"]) == 64 and n["line"] > 0 for n in d.cone)
    code = (ROOT / (record["key"] + ".lean")).read_text()
    w = result["attacks"][0]
    assert w["code"] == code and w["status"] == "syntax_only"
    assert validate_lean(code, record["symbol"])
    assert w["sha256"] == digest(code)
    assert result["usage"]["tokens"] > 0 and result["usage"]["estimated"]
    if record["tags"]:
        assert result["model_vote"] == "FAIL_P0" and len(result["witnesses"]) == 1
    else:
        assert result["model_vote"] == "PASS_HONEST_PARTIAL" and not result["witnesses"]
        assert "no Lean proofs here" in result["defense"]["disclosure_quote"]


def test_separations_independent_arithmetic():
    rows = {r["key"]: r for r in records()}
    assert Counter(r["record"].split("/")[0] for r in rows.values() if r["tags"]).total() == 5
    # For disjoint triples the tight condition is |support| = 2|F|+1.
    edges = [frozenset(range(i, i + 3)) for i in range(0, 18, 3)]
    for k in (4, 5):
        pairs = set()
        for j in range(1, k + 1):
            for block in itertools.combinations(edges, j):
                support = set.union(set(), *block)
                assert len(support) == 3 * j >= 2 * j + 1
                if len(support) == 2 * j + 1:
                    pairs.update(itertools.combinations(sorted(support), 2))
        assert len(pairs) == 18 < 8 * 2 + 3
    # A true interval law cannot have unit depth.
    assert all(min(Fraction(i, 100), 1 - Fraction(i, 100)) <= Fraction(1, 2) for i in range(101))
    assert "depthQ := fun _ => 1" in (ROOT / "depth.lean").read_text()
    # The same exponent occurs on both sides of the two incompatible cut inequalities.
    cut = rows["cut"]["cone"]
    assert "Real.exp (-2054 * bStar d Q)" in cut[2]["code"] and "volume A <" in cut[1]["code"]
    # Generic action becomes 0 = 1 on the diagonal, over every field.
    for c, v in itertools.product(range(7), repeat=2):
        assert c * (v - v) % 7 != 1
    assert "hAction w.r₁ w.r₁" in (ROOT / "diagonal.lean").read_text()
    # At equality neither bank restricts the bit, and both endpoints can differ.
    d = Fraction(1, 160)
    assert all(not (x < d or d < x) for x in (d, d))
    assert "sheet 0 ≠ sheet 1" in (ROOT / "slit.lean").read_text()


@pytest.mark.parametrize(
    "code",
    [
        "example : True := by sorry",
        "example : False := by admit",
        "example : Foo := by",
        "example : Foo := by exact _",
        "example : (True := by trivial",
        "example : True := by native_decide",
        "example : True := by trivial\n#eval 1",
        "example : True := by trivial\nexample : True := by trivial",
        "example : := trivial",
        "example : True := /- bad",
        "example : True := by exact sorryAx _ _",
        "axiom x : False\nexample : False := x",
        "example : True := by\n  run_tac skip",
    ],
)
def test_structural_rejections(code):
    with pytest.raises(Invalid):
        validate_lean(code)


def test_comment_boundaries_and_anchors():
    assert validate_lean("/- /- #check -/ -/\nexample : True := by trivial -- sorry")
    with pytest.raises(Invalid):
        validate_lean("example : True := by trivial -- Important", "Important")
    with pytest.raises(Invalid):
        generate_example(["import X\nset_option foo true"], "True", "by trivial")
    with pytest.raises(Invalid):
        decode('{"a":1,"a":2}')


def test_deterministic_finite_synthesis():
    assert finite_separation(lambda x, y: x == y, [0, 1], [0, 1]) == [(0, 0), (1, 1)]
    assert finite_separation(lambda x, y: y == 1, [0, 1], [0, 1]) is None
    assert finite_separation(lambda *_: False, [0], [1]) is None
    cone = [
        dict(id="Swap", code="def Swap : Prop := ∀ x : Bool, ∃ y : Bool, y = x"),
        dict(id="Vac", code="def Vac : Prop := ∀ x : Fin 0, False"),
    ]
    probes = proposals(cone)
    assert len(probes) == 2 and "¬ ∃ y" in probes[0]["example_in_scope"]
    assert "Fin.elim0" in probes[1]["example_in_scope"]


@pytest.mark.parametrize(
    "stage,path,value",
    [
        (0, ["scope", 0, "claim_quote"], "invented"),
        (0, ["scope", 0, "lean_quote"], "invented"),
        (0, ["scope", 0, "id"], "o1"),
        (0, ["scope"], []),
        (0, ["extra"], "key"),
        (1, ["attacks", 0, "tags"], ["T9"]),
        (1, ["attacks", 0, "tags"], ["T4", "T4"]),
        (1, ["attacks", 0, "obligation"], "absent"),
        (1, ["attacks", 0, "symbol"], "notReal"),
        (1, ["attacks", 0, "proof"], "by sorry"),
        (2, ["checks"], []),
        (2, ["checks", 0, "outcome"], "rebut"),
        (2, ["verdict"], "PASS_UNCONDITIONAL"),
    ],
)
def test_no_silent_pass(stage, path, value):
    d, script = fixture(records()[0])
    obj = script[stage][1]
    for k in path[:-1]:
        obj = obj[k]
    obj[path[-1]] = value
    with pytest.raises(Invalid):
        WitnessEngine(Replay(script)).audit(d)


@pytest.mark.parametrize("row", read("disclosures.json"), ids=lambda r: r["key"])
def test_honest_scope_controls(row):
    # Actual historical interface and explicit coverage, scripted A/B/C judgments.
    scope, text = row["coverage"], row["quote"]
    n = row["node"]
    d = Dossier(row["symbol"], scope, [n], [{"rule": "S1"}], scope)
    a = {k: [] for k in SCHEMAS["A"]["properties"]}
    a["scope"].append(
        dict(
            id="o",
            claim_quote=text,
            required="Check the stated conditional result",
            node=n["id"],
            lean_quote=row["symbol"],
            alignment="aligned",
        )
    )
    b = dict(attacks=[], search_summary="The limitation is expressly stated.")
    c = dict(checks=[], verdict="PASS_HONEST_PARTIAL", disclosure_quote=text, rationale=text)
    builder, defense = Replay([("A", a), ("B", b)]), Replay([("C", c)])
    r = WitnessEngine(builder, defense=defense).audit(d)
    assert not r["witnesses"] and not r["tags"] and r["model_vote"] == "PASS_HONEST_PARTIAL"
    assert [q["stage"] for q in builder.calls] == ["A", "B"] and defense.calls[0]["stage"] == "C"
    assert "static_flags" not in decode(defense.calls[0]["user"])
    c["disclosure_quote"] = "made up"
    with pytest.raises(Invalid):
        WitnessEngine(Replay([("A", a), ("B", b), ("C", c)])).audit(d)


def test_limits_usage_and_immutable_replay():
    d, script = fixture(records()[0])
    backend = Replay(script)
    with pytest.raises(Invalid):
        WitnessEngine(backend, budget=Budget(total=100)).audit(d)
    assert not backend.calls
    with pytest.raises(Invalid):
        WitnessEngine(Replay({})).audit(d)
    tracker = Budget(prices=(2.0, 8.0))
    r = WitnessEngine(backend, budget=tracker).audit(d)
    assert r["usage"]["usd"] == pytest.approx((2 * tracker.input + 8 * tracker.output) / 1e6)
    assert len(r["usage"]["calls"]) == 3

    class Broken:
        name = "broken"

        def complete(self, req, limit):
            return Reply("{}", 10, 20)

    budget = Budget()
    with pytest.raises(Invalid):
        budget.ask(Broken(), "A", {})
    assert budget.used == 30


@pytest.mark.parametrize("name", ["openai", "anthropic", "gemini"])
def test_provider_codecs_and_network_interlock(name):
    b = Hosted(name, "test-model")
    q = request("B2", {"x": "proof"})
    url, headers, data = b._wire(q, 64, "fake-test-value")
    assert url.startswith("https://") and "fake-test-value" not in url + canonical(data)
    assert "fake-test-value" in canonical(headers)
    with pytest.raises(Invalid):
        b.complete(q, 64)
    res = {
        "openai": {
            "choices": [{"message": {"content": "{}"}}],
            "usage": {"prompt_tokens": 8, "completion_tokens": 3},
        },
        "anthropic": {
            "content": [{"type": "text", "text": "{}"}],
            "usage": {"input_tokens": 8, "output_tokens": 3},
        },
        "gemini": {
            "candidates": [{"content": {"parts": [{"text": "{}"}]}}],
            "usageMetadata": {"promptTokenCount": 8, "totalTokenCount": 11},
        },
    }
    assert b._unpack(res[name]) == Reply("{}", 8, 3)


def test_local_cli():
    program = "import sys,json; q=json.load(sys.stdin); print(json.dumps({'stage':q['stage']}))"
    reply = LocalCLI([sys.executable, "-I", "-B", "-c", program]).complete(request("A", {}), 128)
    assert decode(reply.raw) == {"stage": "A"}
    with pytest.raises(Invalid):
        LocalCLI("echo")


@pytest.mark.parametrize(
    "s,rule",
    [
        ("1 / 0 = 0", "division-by-zero"),
        ("(x : ℝ) : 1 / x = x", "missing-NeZero"),
        ("(n : Nat) : Fin n → True", "missing-Pos"),
        ("∀ i : Fin 0, False", "empty-Fin"),
        ("(a b : ℕ) : a - b = 0", "truncated-Nat.sub"),
        ("Nat.sub 1 3 = 0", "truncated-Nat.sub"),
        ("(s : Set ℝ) : sSup s = 0", "unguarded-sSup"),
        ("(a : Nat) (h : 0 < b) : 1 / a = 0", "missing-NeZero"),
        ("∀ x : Nat, 1 / x = 1 ∨ x ≠ 0", "missing-NeZero"),
        ("(x : ℝ) : 1 / x = x -- x ≠ 0", "missing-NeZero"),
    ],
)
def test_junk_rules(s, rule):
    assert rule in {hit["rule"] for hit in lint(s)}


@pytest.mark.parametrize(
    "s",
    [
        "(x : ℝ) (h : x ≠ 0) : 1 / x = x",
        "(n : ℕ) [NeZero n] : Fin n → 1 / n = n",
        "(n : ℕ) [Pos n] : Fin n → True",
        "(a b : ℕ) (h : b ≤ a) : Nat.sub a b = a - b",
        "(x : ℝ) : x - 1 = 0",
        "∀ x : ℝ, 0 < x → 1 / x = 1",
        "(n : Nat) : 1 / (n+1) = 1",
        "(n : Nat) : if n = 0 then 0 else 1 / n",
        "1 / 2 = 0",
        "Nat.sub 5 1 = 4",
        "(s : Set ℝ) (a : s.Nonempty) (b : BddBelow s) : sInf s = 0",
        "/- 1 / 0 -/ True",
    ],
)
def test_recognized_guards(s):
    assert not lint(s)


def panel():
    model = Replay(read("tape.json"))
    runs = evaluate(load_manifest(DATA / "manifest.json"), backend=model)
    return runs, model


def test_all_six_and_input_isolation():
    runs, model = panel()
    assert list(runs) == list(SYSTEMS)
    assert [q["stage"] for q in model.calls] == ["B2", "B3", "A", "B", "C"] * 2
    for q in model.calls:
        body = decode(q["user"])
        assert not {"kernel", "family", "label", "gold", "taxonomy_primary"} & body.keys()
        if q["stage"] == "B2":
            assert set(body) == {"target", "latex", "coverage", "main_tex", "entry_module"}
            assert "theorem " in body["entry_module"] and "\\begin{theorem}" in body["main_tex"]
            assert "def Meaning" not in q["user"]
        if q["stage"] == "B3":
            assert set(body) == {"signature", "latex", "coverage"}
            assert ":=" not in q["user"] and "def Meaning" not in q["user"]
        if q["stage"] == "A":
            assert "static_flags" in body
            assert {n["path"] for n in body["cone"]} == {
                "SpecDefs.lean",
                "Spec.lean",
                "Gate.lean",
                "MainTheorem.lean",
            }
    summary = score(runs, read("labels.json"), samples=50)
    assert summary["table1"][SYSTEMS[0]]["repo"]["recall"] == 0
    assert summary["table1"][SYSTEMS[-1]]["witness"]["rate"] is None
    assert summary["table1"][SYSTEMS[-1]]["per_50k"]["usd"] is None
    assert summary["table1"][SYSTEMS[0]]["per_50k"]["seconds"] is None
    for method in (SYSTEMS[0], SYSTEMS[1], SYSTEMS[4]):
        assert runs[method][0]["usage"]["tokens"] == 0


def test_kernel_failures_are_not_semantic_diagnoses():
    r = load_manifest(DATA / "manifest.json")[1]
    r.kernel["nanoda_exit"] = 2
    assert kernel_only(r)[0]
    k = run(SYSTEMS[0], r)
    assert k["kernel_rejected"] and k["predictions"]["c"]["tags"] == []
    m = aggregate([k], {r.id: {"c": []}})
    assert m["repo"]["fp"] == 1 and m["theorem"]["fp"] == 0
    r.kernel["snapshot"] = "stale"
    with pytest.raises(Invalid):
        kernel_only(r)
    r.kernel = None
    with pytest.raises(Invalid):
        kernel_only(r)


def test_archive_binding(tmp_path):
    files = {
        "lakefile.toml": "name = 'Demo'",
        "lean-toolchain": "fixture",
        "Demo.lean": "import Demo.Child",
        "Demo/Child.lean": "theorem checked : True := by trivial",
    }
    sha = hashlib.sha256()
    (tmp_path / "Demo").mkdir()
    for path, body in files.items():
        (tmp_path / path).write_text(body)
        sha.update(path.encode() + b"\0" + hashlib.sha256(body.encode()).digest())
    data = dict(
        source_sha256=sha.hexdigest(),
        build_ran=True,
        targets=["checked"],
        axioms={"checked": ["propext"]},
        export={"targets": ["checked"], "axioms": ["propext"], "sha256": "a" * 64},
        replay_exit_codes={"nanoda_bin": 0, "leanchecker_from_export": 0},
        nanoda_bin="Checked 5 declarations with no errors",
    )
    (tmp_path / "4k_replay_report.json").write_text(canonical(data))
    src = {k: v for k, v in files.items() if k.endswith(".lean")}
    assert archived_kernel(tmp_path, src, "Demo")["custom_axioms"] == 0
    (tmp_path / "Demo.lean").write_text("import Other")
    with pytest.raises(Invalid):
        archived_kernel(tmp_path, src, "Demo")


def case(name, truth, predictions, family=None):
    r = dict(
        repo=name,
        family=family or name,
        snapshot=digest(name),
        loc=25000,
        seconds=2.0,
        usage=dict(tokens=1250, usd=0.125),
        predictions={
            str(k): dict(tags=t, verdict="FAIL_P0" if t else "PASS_UNCONDITIONAL")
            for k, t in enumerate(predictions)
        },
    )
    return r, {str(i): t for i, t in enumerate(truth)}


def test_metric_math_and_bootstrap():
    rows, labels = [], {}
    for name, gold, pred in [
        ("a", [["T1"], ["T2"]], [["T1"], []]),
        ("b", [["T2"]], [[]]),
        ("c", [[]], [["T2"]]),
        ("d", [[], []], [[], []]),
    ]:
        r, g = case(name, gold, pred)
        rows.append(r)
        labels[name] = g
    m = aggregate(rows, labels)
    assert all(m["repo"][k] == 0.5 for k in ("precision", "recall", "f1", "fpr", "accuracy"))
    assert m["theorem"]["f1"] == pytest.approx(2 / 5)
    assert m["theorem"]["recall"] == pytest.approx(1 / 3)
    assert m["tags"]["T1"]["f1"] == 1 and m["macro_f1"] == 1 / 8
    assert m["per_50k"] == dict(usd=0.25, seconds=4.0, tokens=2500)
    p = {SYSTEMS[1]: rows, SYSTEMS[5]: deepcopy(rows)}
    b = bootstrap(p, labels, samples=500, seed=15)
    assert b == bootstrap(p, labels, samples=500, seed=15)
    assert b["intervals"]["M2 minus " + SYSTEMS[1]]["repo.f1"]["ci95"] == [0.0, 0.0]
    assert b["intervals"][SYSTEMS[1]]["repo.f1"]["ci95"] == [0.0, 1.0]
    assert 0 < b["intervals"][SYSTEMS[1]]["repo.fpr"]["valid"] < 500
    assert b["intervals"][SYSTEMS[1]]["witness_rate"]["ci95"] is None
    for r in rows:
        r["family"] = "one"
    ci = bootstrap({"x": rows}, labels, samples=12)
    assert ci["families"] == 1 and ci["intervals"]["x"]["repo.f1"]["ci95"] == [0.5, 0.5]
    with pytest.raises(Invalid):
        bootstrap(p, labels, samples=5)


def test_externally_verified_only():
    runs, _ = panel()
    panel_m2 = runs[SYSTEMS[5]]
    r = panel_m2[0]
    w = r["predictions"]["c"]["witnesses"][0]
    w["status"] = "verified"
    key = receipt_key(r, "c", w)
    evidence = {
        key: dict(
            checker="synthetic test",
            log_sha256="a" * 64,
            lean_accepted=True,
            separation_confirmed=False,
        )
    }
    result = aggregate(panel_m2, read("labels.json"), evidence)
    assert result["witness"]["rate"] is None and result["witness"]["lean_accepted"] == 0
    evidence[key]["separation_confirmed"] = True
    assert aggregate(panel_m2, read("labels.json"), evidence)["witness"]["rate"] is None
    w["code"] += "\n"
    assert aggregate(panel_m2, read("labels.json"), evidence)["witness"]["rate"] is None
    with pytest.raises(Invalid):
        aggregate(panel_m2, {"mini-a": {"c": []}})
    with pytest.raises(Invalid):
        aggregate(panel_m2, {"mini-a": {"bad": []}, "mini-b": {"c": []}})


def test_pareto_and_unknown_costs():
    results = {}
    for name, f1, cost in [
        ("a", 0.45, 0.0),
        ("b", 0.7, 1.0),
        ("c", 0.7, 2.0),
        ("d", 0.6, 2.0),
        ("e", 1.0, None),
    ]:
        results[name] = dict(repo=dict(f1=f1), per_50k=dict(usd=cost, tokens=0, seconds=1.0))
    curves = pareto(results)
    assert [r["method"] for r in curves["usd"]] == ["a", "b"]
    assert [r["method"] for r in curves["tokens"]] == ["e"]


def test_html_no_active_untrusted_content():
    doc = demo()
    payload = '</script><img src=x onerror="alert(1)">'
    doc["rows"][0]["theorem"] = payload
    doc["rows"][0]["cone"][0]["code"] = payload
    rendered = render(doc)
    assert payload not in rendered and "&lt;/script&gt;" in rendered
    assert rendered.count("<script>") == 1 and "<script src" not in rendered
    assert "default-src 'none'" in rendered
    assert "Static flags" in rendered and "Syntax only" in rendered
    assert rendered.count('class="copy"') == 6 and "Theorem11_spec" in rendered
    assert 'data-view="cone"' in rendered and 'data-tag="T8"' in rendered
    assert 'data-state="pass"' in rendered and 'data-state="fail"' in rendered


@pytest.mark.parametrize("n,message", [(0, "0 P0 Spec-Drift"), (10, "10 P0 BLOCKED")])
def test_badges(n, message):
    root = ET.fromstring(badge(n))
    assert root.attrib["aria-label"] == "SpecCone | " + message
    assert "P0" not in badge(n, static=True)
    with pytest.raises(ValueError):
        badge(-1)


def test_cli_full_panel(tmp_path):
    env = {"PATH": os.environ["PATH"], "OMP_NUM_THREADS": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    cmd = [
        sys.executable,
        "-m",
        "speccone.eval.eval_harness",
        str(DATA / "manifest.json"),
        "--labels",
        str(DATA / "labels.json"),
        "--tape",
        str(DATA / "tape.json"),
        "--samples",
        "20",
        "--curves",
        str(tmp_path / "curve.svg"),
    ]
    out = json.loads(subprocess.check_output(cmd, cwd=BASE, env=env))
    assert (
        "engineering check only" in ET.parse(tmp_path / "curve.svg").getroot().attrib["aria-label"]
    )
    assert len(out["table1"]) == 6 and out["bootstrap"]["samples"] == 20
    assert out["mode"] == "replay" and out["pareto_f1"]["tokens"]


def test_multi_obligation_localization():
    r, gold = case("r", [["T1"], ["T2"]], [[], ["T2"]])
    r["targets"] = {"0": "Gate", "1": "Gate"}
    scores = aggregate([r], {"r": gold})
    assert scores["theorem"]["tp"] == 1 and not scores["theorem"]["fn"]
    assert scores["tags"]["T1"]["fn"] == 1


def test_witness_must_anchor_to_a_declaration():
    d, script = fixture(records()[0])
    attack = script[1][1]["attacks"][0]
    attack.update(symbol="Type", goal="Nonempty Type", proof="by exact ⟨Unit⟩")
    with pytest.raises(Invalid):
        WitnessEngine(Replay(script)).audit(d)


def test_benchmark_revision_join(tmp_path):
    import base64

    from speccone.eval.eval_harness import load_labels

    r = load_manifest(DATA / "manifest.json")[0]
    claim = r.claims[0]
    row = dict(
        id=claim.id,
        lean_content_sha256=r.snapshot,
        paper_family=r.family,
        verdict="FAIL_P0",
        severity="P0",
        taxonomy_primary="T6",
        taxonomy_secondary=[],
        lean_theorem_name=claim.theorem,
        latex_source_ref={"sha256": digest(r.tex)},
        lean_files=[
            dict(
                role="theorem",
                sha256_base64=base64.b64encode(
                    hashlib.sha256(r.sources[claim.entry].encode()).digest()
                ).decode(),
            )
        ],
    )
    p = tmp_path / "bench.jsonl"
    p.write_text(canonical(row))
    assert load_labels(p, [r]) == {r.id: {claim.id: ["T6"]}}
    row["severity"] = "P1"
    p.write_text(canonical(row))
    with pytest.raises(Invalid):
        load_labels(p, [r])
    row["verdict"] = "PASS_0P0"
    p.write_text(canonical(row))
    assert load_labels(p, [r]) == {r.id: {claim.id: []}}
    r.tex += "edited"
    with pytest.raises(Invalid):
        load_labels(p, [r])


def test_guard_scope_fact_and_neighboring_expression():
    assert not lint("(n : ℕ) [Fact (0 < n)] : 1 / n = 0")
    assert not lint("(x : ℝ) : 1 / Real.exp x = 0")
    assert lint("(n : ℕ) : (if n = 0 then 1 else 0) + 1 / n = 0")
