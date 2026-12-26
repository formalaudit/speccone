from collections import Counter
from dataclasses import replace
from itertools import product
from pathlib import Path

import pytest

from speccone.canonical import POLICY, canonical, digest, loads, sha
from speccone.checks import scan
from speccone.contracts import Contract, ProtectedTarget, replay
from speccone.demo import demo
from speccone.ledger import ENUMS, Review, adjudicate, classify, decide, release, span

V = loads((Path(__file__).parent / "fixtures/policy.json").read_bytes())


@pytest.mark.parametrize("item", V["vectors"], ids=lambda v: v["id"])
def test_policy_vectors(item):
    assert classify(V["base"] | item["patch"]) == item["expect"]


def test_full_policy_cartesian_product():
    decisions = Counter()
    rules = set()
    for args in product(*ENUMS.values()):
        rule, out = decide(dict(zip(ENUMS, args)))
        rules.add(rule)
        decisions[out] += 1
    assert decisions == V["counts"] and sum(decisions.values()) == 10368 and len(rules) == 10


@pytest.mark.parametrize(
    "axes",
    [
        {},
        dict(V["base"], trust="pass"),
        dict(V["base"], extra=True),
        dict(V["base"], review=True),
        None,
    ],
)
def test_invalid_policy_input(axes):
    assert classify(axes) == "REVIEW"


def test_hash_and_span():
    assert canonical({"\ue000": 1, "😀": 2}) == '{"😀":2,"\ue000":1}'
    assert (
        canonical([1e-6, 1e-7, 1e21, 1e20, -0.0, 2**53])
        == '[0.000001,1e-7,1e+21,100000000000000000000,0,"9007199254740992"]'
    )
    assert digest({"b": 2, "a": 1}) == sha(b'{"a":1,"b":2}')
    for msg in ('{"k":3,"k":3}', "Infinity", "NaN", "1e400"):
        with pytest.raises(ValueError):
            loads(msg)
    assert span("一\nβ".encode(), "a.tex", 4, 6, "β")["line"] == 2
    for path in ("../x", "/x", "ok"):
        with pytest.raises(ValueError):
            span(b"bad", path, 0, 3, "wrong" if path == "ok" else "bad")


def sample(i=0):
    return list(demo()["snapshots"].values())[i]["rows"][0]


def target(i=1, **options):
    row = sample(i)
    c = Contract(**row["contract"])
    c = replace(
        c,
        kind="W3",
        direction="per_output",
        expected_goal="∀ n : Nat, n ≤ n + 1",
        provenance="fixture reviewer",
        material=True,
        **options,
    )
    row.update(contract_id=c.id, obligation_id=c.obligation(row["claim_id"]), unresolved=[])
    t = ProtectedTarget(
        c,
        row["claim_id"],
        digest("root_type"),
        digest("defs"),
        digest("env"),
        "test pin",
        digest("checker"),
        "Auditor.check",
        "review signature",
        row["proof_closure_digest"],
    )
    return row, t


BODY = b"by intro n; exact Nat.le_succ n"


def fixture_checker(t, body):
    return dict(
        t.expected(body),
        independent_replay_result="accepted",
        reachable_axioms=["propext"],
        axiom_report=f"'{t.refute_name}' depends on axioms: [propext]",
        unresolved_constants=[],
    )


def test_no_review_no_authentication():
    r, t = target()
    assert replay(t, BODY).status == "not_checked"
    assert not release([], [])
    for vote in ("FAIL_P0", "PASS_UNCONDITIONAL", "REVIEW"):
        row = adjudicate(r, t.contract, model_vote=vote)
        assert row["outcome"] == "REVIEW" and row["receipts"] is None
        assert not release([row], [r["obligation_id"]])
    checked = replay(t, BODY, fixture_checker)
    assert adjudicate(r, t.contract, replay=checked)["outcome"] == "REVIEW"


@pytest.mark.parametrize(
    "key",
    [
        "trusted_env_hash",
        "toolchain_pin",
        "root_name",
        "root_type_hash",
        "definition_closure_hash",
        "proof_hash",
        "actual_goal_hash",
        "actual_type",
        "expected_type",
        "clause_path",
        "closed_context",
        "proof_name",
        "proof_closure_digest",
        "refute_name",
        "reference_signature",
        "checker_build_hash",
        "checked_artifact_hash",
        "contract_id",
        "obligation_id",
        "type_comparison",
        "receipt_key",
        "policy_pin",
    ],
)
def test_tr1_no_replay_on_changed_binding(key):
    r, t = target()

    def mismatched(t, b):
        return dict(fixture_checker(t, b), **{key: "changed"})

    assert replay(t, BODY, mismatched).status == "not_checked"


@pytest.mark.parametrize(
    "patch,expected",
    [
        (dict(reachable_axioms=["sorryAx"]), "rejected"),
        (dict(reachable_axioms=["newAssumption"]), "rejected"),
        (dict(independent_replay_result="rejected"), "rejected"),
        (dict(independent_replay_result="timeout"), "not_checked"),
        (dict(unresolved_constants=["Missing"]), "not_checked"),
    ],
)
def test_replay_failure_distinct_from_absence(patch, expected):
    r, t = target()
    res = replay(t, BODY, lambda t, b: fixture_checker(t, b) | patch)
    assert res.status == expected
    row = adjudicate(r, t.contract, replay=res)
    assert row["outcome"] == ("TRUST_BLOCK" if expected == "rejected" else "REVIEW")


def test_positive_and_negative_are_directional():
    for i, scope, proof, outcome in [
        (1, "full", "closed", "UNCONDITIONAL"),
        (2, "reduction", "conditional", "HONEST_CONDITIONAL"),
    ]:
        row, t = target(i)
        oid = row["obligation_id"]
        reviews = [Review(oid, "A", scope, proof, "matches", "checked all protected rows")]
        res = replay(t, BODY, fixture_checker)
        decided = adjudicate(row, t.contract, reviews=reviews, replay=res)
        assert decided["outcome"] == outcome and decided["artifact_trust"] == "KERNEL_CLEAN"
        assert release([decided], [oid], approved_reductions=[oid] if i == 2 else [])
        assert not release([decided], ["other", oid])
        assert not release([decided, decided], [oid])
        wrong = replace(t.contract, direction="exists_output")
        assert adjudicate(row, wrong, reviews=reviews, replay=res)["outcome"] == "REVIEW"
    row, t = target(polarity="negative")
    review = Review(
        row["obligation_id"],
        "A",
        "full",
        "fragment",
        "formal_conflict",
        "necessary clause",
        tags=("T6", "T1", "T2"),
    )
    res = replay(t, BODY, fixture_checker)
    judgment = adjudicate(row, t.contract, reviews=[review], replay=res)
    assert judgment["outcome"] == "P0_FORMAL" and judgment["primary_tag"] == "T1"
    assert (
        adjudicate(row, t.contract, reviews=[review, replace(review, agreed=False)], replay=res)[
            "outcome"
        ]
        == "REVIEW"
    )


def test_brown_and_wahl_review_branches():
    for scope, proof, relation, expected in [
        ("partial", "readback_only", "matches", "HONEST_PARTIAL"),
        ("full", "fragment", "report_conflict", "P0_REPORT"),
    ]:
        row = sample()
        c = replace(Contract(**row["contract"]), direction="disclosure", material=True)
        oid = c.obligation(row["claim_id"])
        row.update(contract_id=c.id, obligation_id=oid, disclosure_quote=c.reference)
        inv = dict(snapshot_id=c.snapshot_id, obligation_id=oid, complete=True, items=["bundle"])
        r = Review(oid, "reviewer", scope, proof, relation, "same version", digest(inv))
        out = adjudicate(row, c, reviews=[r], inventory=inv)
        assert out["outcome"] == expected and not release([out], [oid])
        assert out["artifact_trust"] == "NOT_CHECKED"
        assert (
            adjudicate(row, c, reviews=[r], inventory=dict(inv, complete=False))["outcome"]
            == "REVIEW"
        )
        assert (
            adjudicate(dict(row, disclosure_quote=None), c, reviews=[r], inventory=inv)["outcome"]
            == "REVIEW"
        )


def test_bytes_not_whitespace_and_metadata(tmp_path):
    f = tmp_path / "Main.lean"
    f.write_bytes(b"theorem t : True := trivial\r\n")
    a = scan(tmp_path)["ledger"]
    row = a["rows"][0]
    assert row["quote"].encode() == f.read_bytes()
    assert {key for keys in POLICY["groups"].values() for key in keys} <= row.keys()
    f.write_text("theorem t : True := trivial\n")
    b = scan(tmp_path)["ledger"]
    assert a["snapshot_id"] != b["snapshot_id"]
    (tmp_path / "lean-toolchain").write_text("different")
    assert scan(tmp_path)["ledger"]["snapshot_id"] != b["snapshot_id"]


@pytest.mark.parametrize(
    "src", ["theorem x : True := by sorry", "axiom a : True\ntheorem x : True := a"]
)
def test_trust_blocks_are_separate(tmp_path, src):
    (tmp_path / "Main.lean").write_text(src)
    r = scan(tmp_path)["ledger"]["rows"][0]
    assert r["outcome"] == r["artifact_trust"] == "TRUST_BLOCK"


def test_shared_group_rejects_individually_verified_incompatible_witnesses():
    rows = []
    for index in range(2):
        r, t = target()
        c = replace(t.contract, shared_group="threshold", clause_path=f"part{index}")
        oid = c.obligation(r["claim_id"])
        r.update(
            clause_path=c.clause_path, contract_id=c.id, obligation_id=oid, shared_group="threshold"
        )
        t = replace(t, contract=c)
        assert replay(t, BODY, fixture_checker).status == "not_checked"

        def same_checker(t, body):
            return dict(fixture_checker(t, body), shared_witness_hash=digest(index))

        receipt = replay(t, BODY, same_checker)
        reviews = [Review(oid, "signoff", "full", "closed", "matches", "fixture")]
        rows.append(adjudicate(r, c, replay=receipt, reviews=reviews))
    assert all(r["outcome"] == "UNCONDITIONAL" for r in rows)
    assert not release(rows, [r["obligation_id"] for r in rows])
