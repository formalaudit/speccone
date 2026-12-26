from copy import deepcopy
from dataclasses import replace
from itertools import combinations, product

import pytest

from speccone.shared_witness import Problem, check_uniformity, solve, verify


def table(masks, k=3, obs=None):
    n = len(masks)
    return Problem(
        tuple(range(n)),
        tuple(range(k)),
        obs if obs is not None else ("z",) * n,
        masks,
        ("covered",) * n,
        True,
        "test table",
    )


def test_enumerate_every_relation_and_all_27_choices():
    good = bad = dual = nonconstant = pairwise_trap = 0
    for masks in product(range(1, 8), repeat=3):
        p = table(masks)
        cert = solve(p)
        choices = [
            t
            for t in product(range(3), repeat=3)
            if all(mask & (1 << a) for a, mask in zip(t, masks))
        ]
        g = any(len(set(t)) == 1 for t in choices)
        b = any(len(set(t)) > 1 for t in choices)
        assert cert["realizable"] == g and verify(p, cert)
        if not g:
            assert len(cert["conflict"]) <= 3
        good += g
        bad += not g
        dual += g and b
        nonconstant += b
        pairwise_trap += not g and all(x & y for x, y in combinations(masks, 2))
    assert (good, bad, dual, nonconstant, pairwise_trap) == (169, 174, 166, 340, 6)


def test_full_table_admits_constant_choice():
    p = table([3, 3], 2)
    assert solve(p)["strategy"] == [dict(observation="z", action=0, worlds=[0, 1])]
    assert verify(p, solve(p))


def test_minimal_three_way_conflict():
    p = table([3, 6, 5, 3])
    cert = solve(p)
    assert len(cert["conflict"]) == 3 and verify(p, cert)
    assert not verify(p, dict(cert, conflict=[0, 1, 2, 3]))
    assert not verify(p, dict(cert, action_ids=[0, 1]))
    assert not verify(p, dict(cert, exclusions=cert["exclusions"][:2]))
    assert not verify(p, dict(cert, observation="another"))
    broken = deepcopy(cert)
    broken["exclusions"][0]["world"] = 0
    assert not verify(p, broken)


def test_shr_separate_entries_different_observations_and_empty_input():
    assert not check_uniformity([1, 2], [0, 0], 2)["realizable"]
    assert check_uniformity([1, 2], [0, 1], 2)["realizable"]
    assert solve(table([]))["strategy"] == []
    p = table([3, 6, 3], obs=("a", "b", "a"))
    cert = solve(p)
    assert verify(p, cert)
    assert not verify(p, dict(cert, strategy=cert["strategy"][:1]))
    assert not verify(replace(p, reference_binding="another"), cert)
    cert["strategy"][0]["worlds"] = [0]
    assert not verify(p, cert)
    assert len(solve(table([0, 7]))["conflict"]) == 1


@pytest.mark.parametrize(
    "patch",
    [
        dict(mode="randomized"),
        dict(mode="multi_round"),
        dict(reference_binding=""),
        dict(enumeration_coverage=False),
        dict(admissibility_proofs=("a",)),
        dict(observation_class=(None, None)),
        dict(allowed_action_bitsets=(1, 8)),
        dict(action_ids=(1, 1, 2)),
        dict(world_ids=(0, 0)),
        dict(allowed_action_bitsets=(True, 1)),
    ],
)
def test_refusals(patch):
    with pytest.raises(ValueError):
        replace(table([1, 2]), **patch)


def test_cross_entry_shared_strategy():
    from speccone.shared_witness import combine

    a, b = table([1], 2), table([2], 2)
    assert solve(a)["realizable"] and solve(b)["realizable"]
    p = combine([("left", "threshold", a), ("right", "threshold", b)])
    assert not solve(p)["realizable"] and verify(p, solve(p))
    with pytest.raises(ValueError):
        combine([("left", "g", a), ("right", "other", b)])


def test_no_boolean_alias_or_mixed_sign_certificate():
    p = table([1, 2], 2)
    c = solve(p)
    assert not verify(p, dict(c, strategy=[]))
    assert not verify(p, dict(c, action_ids=[False, True]))
    assert not verify(p, dict(c, conflict=[False, True]))
    q = table([1, 3], 2)
    cert = solve(q)
    cert["strategy"][0]["action"] = False
    assert not verify(q, cert)
