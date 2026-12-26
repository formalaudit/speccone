from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import time
from dataclasses import replace
from pathlib import Path

import pytest
import yaml

from speccone.canonical import digest
from speccone.checks import scan
from speccone.cli import main
from speccone.contracts import Contract
from speccone.demo import VERSIONS, unpack
from speccone.diff import diff
from speccone.eval.baselines import SYSTEMS
from speccone.eval.eval_harness import evaluate, load_manifest, score
from speccone.eval.freeze import freeze, selective_curve
from speccone.ledger import bind_contract
from speccone.neurosymbolic.backends import Replay
from speccone.neurosymbolic.protocol import Invalid, decode
from speccone.neurosymbolic.witness_engine import WitnessEngine
from speccone.neurosymbolic.worked import fixture, records
from speccone.parser import Project
from speccone.skeleton import grounding, quantifiers

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "tests/fixtures"


def test_demo_diff_offline(monkeypatch, tmp_path, capsys):
    def blocked(*args, **kwargs):
        pytest.fail("outside call")

    monkeypatch.setattr("subprocess.Popen", blocked)
    monkeypatch.setattr("urllib.request.urlopen", blocked)
    start = time.perf_counter()
    assert main(["demo"]) == 0 and time.perf_counter() - start < 1
    out = capsys.readouterr().out
    for term in (
        "What Changed in the Proof?",
        "StepBound.upper",
        "Repair.lean",
        "disclosure_narrowed",
        "no replayed witness",
    ):
        assert term in out
    unpack(tmp_path)
    a, b, c, trap = [str(tmp_path / v) for v in VERSIONS]
    for path, change in [
        (a, "still_undisclosed"),
        (b, "constructor_repair"),
        (c, "disclosure_narrowed"),
        (trap, "dead_constructor_unlinked"),
    ]:
        assert main(["diff", a, path, "--json"]) == 0
        row = json.loads(capsys.readouterr().out)["changes"][0]
        assert row["change"] == change and row["proof_changed"] == (path in (b, trap))
    (Path(b) / "Main.lean").write_text(
        "import Repair\ntheorem nextBound (n : Nat) : n ≤ n + 1 := Nat.le_succ n"
    )
    assert diff(a, b)["changes"][0]["change"] == "removed_unresolved"


def test_installed_module_from_repo():
    out = subprocess.check_output([sys.executable, "-m", "speccone", "demo"], text=True, cwd=ROOT)
    assert "Nat.le_succ" in out


@pytest.mark.parametrize(
    "fmt", ["json", "ledger", "md", "html", "sarif", "palomar", "formalization.yaml"]
)
def test_formats_and_untrusted_content(tmp_path, capsys, fmt):
    (tmp_path / "Main.lean").write_text(
        "structure R where\n  ok : True\ntheorem t (x : R) : True := x.ok"
    )
    raw = "\\begin{theorem}\\label{t}α</script><img src=x onerror=alert(1)>\\end{theorem}"
    (tmp_path / "paper.tex").write_text(raw)
    assert main(["scan", str(tmp_path), "--format", fmt, "--tex", str(tmp_path / "paper.tex")]) == 0
    out = capsys.readouterr().out
    if fmt == "html":
        assert "<img src=x" not in out and "&lt;/script&gt;" in out and "default-src 'none'" in out
    elif fmt == "sarif":
        assert "onerror" not in out and str(tmp_path) not in out
        rule = json.loads(out)["runs"][0]["results"][0]
        assert rule["ruleId"].startswith("SpecCone/") and rule["partialFingerprints"]
    elif fmt == "md":
        assert "Assumption ledger" in out and "No export" in out
    elif fmt in ("palomar", "formalization.yaml"):
        x = yaml.safe_load(out)["alignment"]
        if fmt.endswith(".yaml"):
            x = x["speccone"]
        assert x["claims"][0]["quote"] == raw
    else:
        x = json.loads(out)
        ledger = x["ledger"] if fmt == "json" else x
        row = ledger["rows"][0]
        assert row["outcome"] == "REVIEW" and ledger["row_digest"] == digest(ledger["rows"])


def test_fail_closed_policy_separate_from_exit_zero(tmp_path, capsys):
    (tmp_path / "Main.lean").write_text("theorem t : True := sorry")
    assert main(["scan", str(tmp_path), "--format", "ledger"]) == 0
    f = tmp_path / "ledger.json"
    f.write_text(capsys.readouterr().out)
    assert main(["policy", str(f)]) == 1
    f.write_text('{"schema":"lsa.ledger/2.0","rows":[]}')
    with pytest.raises(SystemExit):
        main(["policy", str(f)])


def test_many_to_many_mapping_and_stale_bytes(tmp_path):
    (tmp_path / "Main.lean").write_text("theorem a : True := trivial\ntheorem b : True := trivial")
    doc = tmp_path / "Paper.md"
    doc.write_bytes("题目\r\nFor every x, jointly.".encode())
    mapping = tmp_path / "map.json"
    spec = dict(
        file="Paper.md",
        quote="For every x, jointly.",
        scope="full",
        roots=["a", "b"],
        clause="main.1",
        shared_group="same threshold",
        allowed_observations=["public x"],
    )
    mapping.write_text(json.dumps([spec, dict(spec, clause="main.2")]))
    rows = scan(tmp_path, mapping=mapping)["ledger"]["rows"]
    assert len(rows) == 4 and len({r["claim_id"] for r in rows}) == 2
    assert len({r["obligation_id"] for r in rows}) == 4
    assert all(r["qualifier_span"]["span_byte_start"] == 8 for r in rows)
    assert all(r["shared_group"] == "same threshold" and r["outcome"] == "REVIEW" for r in rows)
    row = rows[0]
    c = replace(
        Contract(**row["contract"]),
        kind="W2",
        direction="exists_uniform_policy",
        expected_goal="∃ c : Nat, c = 1",
        provenance="auditor",
    )
    assert bind_contract(row, c)["contract_id"] == c.id
    with pytest.raises(ValueError):
        bind_contract(row, replace(c, shared_group="other"))
    doc.write_text("For every y, jointly.")
    with pytest.raises(ValueError):
        scan(tmp_path, mapping=mapping)


def test_incomplete_mapping_archive_only_and_unresolved_tex(tmp_path):
    (tmp_path / "Main.lean").write_text("theorem a : True := trivial")
    (tmp_path / "Statement.md").write_text("Appendix omitted.")
    f = tmp_path / "mapping.json"
    m = dict(
        direction="disclosure",
        file="Statement.md",
        quote="Appendix omitted.",
        roots=[],
        clause="appendix",
        scope="partial",
    )
    f.write_text(json.dumps([m]))
    rows = scan(tmp_path, mapping=f)["ledger"]["rows"]
    assert rows[0]["root_name"] is None and rows[0]["proof_scope"] == "unknown"
    for invalid in [dict(m, trust="verified"), dict(m, roots=["bad"]), dict(m, file="../secret")]:
        f.write_text(json.dumps([invalid]))
        with pytest.raises(ValueError):
            scan(tmp_path, mapping=f)


def test_guard_and_grounding_against_decorations():
    src = """def ConvexMirror (n : Nat) : Prop := let unused := Metric; n = n
theorem t (n : Nat) : (if n = 0 then 0 else 2 / n) = 0 := by decide
"""
    p = Project({"Main.lean": src})
    _, vocab = grounding(p, ["ConvexMirror"])
    assert "Metric" not in vocab
    from speccone.checks import _junk

    assert not list(_junk("(n : Nat) : (if n = 0 then 0 else 2 / n) = 0"))
    assert list(_junk("(n : Nat) : (if n = 0 then 0 else 0) + 2 / n = 0"))
    assert not list(_junk("Foo.Nat.sub x y = 0"))
    assert (
        "Convex" not in grounding(Project({"X.lean": "def A : Prop := Convex = Convex"}), ["A"])[1]
    )


def test_s1a_offline_order_and_independent_scope():
    tree = quantifiers("∃ C : ℕ, ∀ v : ℕ, ∃ t : ℕ, ∀ s : ℕ, s + v ≤ C + t")
    assert tree["nodes"][0]["may_depend_on"] == []
    assert tree["nodes"][2]["may_depend_on"] == ["v"]
    assert len({k for n in tree["nodes"] for k in n["binder_ids"]}) == 4


def test_fixed_contract_precedes_model_and_rejects_goal_changes():
    d, script = fixture(records()[0])
    w = script[1][1]["attacks"][0]
    c = Contract(
        d.snapshot_id,
        d.theorem,
        "atomic",
        "W3",
        "per_output",
        records()[0]["quote"],
        w["goal"],
        "fixture context",
        polarity="negative",
        material=True,
    )
    d = replace(d, contract=c)
    proposal = {k: v for k, v in w.items() if k not in ("id", "goal", "prelude")}
    script[1] = ("B_fixed", proposal)
    script[2][1]["checks"][0]["attack"] = "frozen"
    model = Replay(script)
    report = WitnessEngine(model).audit(d)
    assert report["model_vote"] == "FAIL_P0" and report["outcome"] == "REVIEW"
    assert report["receipt"] is None and "verdict" not in report
    assert all(decode(q["user"])["contract_id"] == c.id for q in model.calls)
    assert report["attacks"][0]["status"] == "syntax_only"
    proposal["goal"] = "True"
    with pytest.raises(Invalid):
        WitnessEngine(Replay(script)).audit(d)
    with pytest.raises(Invalid):
        replace(d, snapshot_id="changed")


def test_reviews_and_backend_errors_remain_in_denominator():
    d, script = fixture(records()[0])
    script[2][1]["verdict"] = "REVIEW"
    assert WitnessEngine(Replay(script)).audit(d)["model_vote"] == "REVIEW"
    m = SYSTEMS[-1]
    r = evaluate(load_manifest(DATA / "manifest.json"), methods=[m], backend=Replay({}))
    result = score(r, decode((DATA / "labels.json").read_bytes()), samples=10)["table1"][m]
    assert result["obligations"] == result["reviews"] == 2
    assert result["decision_coverage"] == result["false_block"] == result["recall"] == 0
    assert result["selective_false_block"] is None


def test_protocol_freeze_and_coverage_curve():
    a = dict(
        id="a",
        family="family",
        problem="p",
        code_lineage="code",
        template="t",
        split="dev",
        snapshot_id="s",
        claim_id="c",
        contract_id="k",
        defect_id="defect",
        license="test",
        release_eligible=True,
        reviewers=["A", "B"],
        adjudication="agreed",
    )
    assert len(freeze([a])) == 64
    for patch in [
        dict(reviewers=["A", "A"]),
        dict(release_eligible=False),
        dict(adjudication="pending"),
    ]:
        with pytest.raises(Invalid):
            freeze([a | patch])
    with pytest.raises(Invalid, match="leakage"):
        freeze([a, dict(a, id="b", split="test")])
    with pytest.raises(Invalid, match="defect"):
        freeze([a, dict(a, id="b")])
    x = list(
        selective_curve(
            [
                dict(material=True, confidence=0.5, prediction="BLOCK"),
                dict(material=False, confidence=None, prediction="REVIEW"),
            ],
            [0.5, 0.6],
        )
    )
    assert x[0]["decision_coverage"] == 0.5 and x[1]["recall"] == 0


def test_workflow_checked_out_caller_is_only_data(tmp_path):
    wf = yaml.safe_load((ROOT / ".github/workflows/scan.yml").read_text())
    assert wf["permissions"] == {"contents": "read"} and "workflow_call" in wf["on"]
    steps = wf["jobs"]["scan"]["steps"]
    assert all(
        re.fullmatch(r"actions/[\w-]+@[a-f0-9]{40}", s["uses"]) for s in steps if "uses" in s
    )
    assert steps[0]["with"]["ref"] == "${{ job.workflow_sha }}"
    assert all(s["with"]["persist-credentials"] is False for s in steps[:2])
    auditor = tmp_path / "auditor"
    auditor.mkdir()
    (auditor / "speccone").symlink_to(ROOT / "speccone")
    subject = tmp_path / "subject"
    subject.mkdir()
    (subject / "Main.lean").write_text("theorem test : True := sorry")
    (subject / "speccone.py").write_text("raise RuntimeError('caller code executed')")
    summary = tmp_path / "summary.md"
    env = {
        k: v
        for k, v in os.environ.items()
        if k in ("TMPDIR", "PATH", "OMP_NUM_THREADS", "PYTHONDONTWRITEBYTECODE")
    }
    env["GITHUB_STEP_SUMMARY"] = str(summary)
    subprocess.run(["bash", "-c", steps[2]["run"]], cwd=auditor, check=True, env=env)
    assert "error · 1" in summary.read_text()
    assert json.loads((tmp_path / "speccone.sarif").read_bytes())["version"] == "2.1.0"


def test_literal_junk_guard_and_prop_readback_distinction(tmp_path):
    (tmp_path / "Main.lean").write_text("""def Statement : Prop := True
theorem Statement_spec : Statement = True := rfl
theorem actual : Statement := trivial
theorem zero : 0 = 0 := rfl
""")
    r = scan(tmp_path)
    assert r["headlines"]["Statement_spec"]["readback"]["paired"]
    assert not r["headlines"]["zero"]["readback"]["proposition_equality"]
    assert "readback" not in r["headlines"]["actual"]


def test_unknown_missing_root_does_not_drop_panel():
    repos = load_manifest(DATA / "manifest.json")
    repos[0].claims[0] = replace(repos[0].claims[0], theorem="missing")
    r = evaluate(repos, methods=[SYSTEMS[-1]], backend=Replay({}))
    assert len(r[SYSTEMS[-1]]) == 2
    assert r[SYSTEMS[-1]][0]["predictions"]["c"]["model_vote"] == "REVIEW"
