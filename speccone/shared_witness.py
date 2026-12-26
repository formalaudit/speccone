"""Single-round deterministic choice on an explicitly enumerated relation."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from operator import and_

from .canonical import canonical, digest


@dataclass(frozen=True)
class Problem:
    world_ids: tuple
    action_ids: tuple
    observation_class: tuple
    allowed_action_bitsets: tuple[int, ...]
    admissibility_proofs: tuple
    enumeration_coverage: bool
    reference_binding: str
    mode: str = "deterministic_one_round"

    def __post_init__(self):
        for field in (
            "world_ids",
            "action_ids",
            "observation_class",
            "allowed_action_bitsets",
            "admissibility_proofs",
        ):
            if not isinstance(getattr(self, field), (tuple, list, range)):
                raise ValueError(f"expected a sequence for {field}")
            object.__setattr__(self, field, tuple(getattr(self, field)))
        n = len(self.world_ids)
        if self.mode != "deterministic_one_round" or self.enumeration_coverage is not True:
            raise ValueError("requires deterministic one-round exhaustive enumeration")
        if (
            not isinstance(self.reference_binding, str)
            or not self.reference_binding.strip()
            or not self.action_ids
        ):
            raise ValueError("missing reference or nonempty action universe")
        if any(
            len(v) != n
            for v in (
                self.allowed_action_bitsets,
                self.observation_class,
                self.admissibility_proofs,
            )
        ) or not all(self.admissibility_proofs):
            raise ValueError("incomplete row evidence")
        for seq in (self.world_ids, self.action_ids, self.observation_class):
            if any(
                type(x) not in (int, str) or x == "" or type(x) is int and abs(x) >= 2**53
                for x in seq
            ):
                raise ValueError("unknown observation or ID")
        if len(set(self.world_ids)) != n or len(set(self.action_ids)) != len(self.action_ids):
            raise ValueError("duplicate ID")
        if any(type(x) is not int or not 0 <= x <= self.full for x in self.allowed_action_bitsets):
            raise ValueError("invalid action bitset")

    @property
    def full(self):
        return (1 << len(self.action_ids)) - 1

    def groups(self):
        groups = {}
        for i, z in enumerate(self.observation_class):
            groups.setdefault(z, []).append(i)
        return groups

    def intersection(self, rows):
        return reduce(and_, (self.allowed_action_bitsets[i] for i in rows), self.full)

    def header(self):
        return dict(
            relation_id=digest(vars(self)),
            action_ids=list(self.action_ids),
            evidence="finite_script",
        )


def solve(problem: Problem):
    """Return one common action per class, or a deletion-minimal empty core."""
    p = problem
    strategy = []
    for z, rows in p.groups().items():
        common = p.intersection(rows)
        if common:
            index = (common & -common).bit_length() - 1
            strategy.append(
                dict(
                    observation=z, action=p.action_ids[index], worlds=[p.world_ids[i] for i in rows]
                )
            )
            continue

        # Each excluded action needs only one row. Remove redundant rows too.
        def excludes(j, choices):
            return next(i for i in choices if not (p.allowed_action_bitsets[i] >> j) & 1)

        core = list(dict.fromkeys(excludes(j, rows) for j in range(len(p.action_ids))))
        for row in core.copy():
            if not p.intersection(i for i in core if i != row):
                core.remove(row)
        return dict(
            **p.header(),
            realizable=False,
            observation=z,
            conflict=[p.world_ids[i] for i in core],
            exclusions=[
                dict(action=a, world=p.world_ids[excludes(j, core)])
                for j, a in enumerate(p.action_ids)
            ],
        )
    return dict(**p.header(), realizable=True, strategy=strategy)


def verify(problem: Problem, cert: dict) -> bool:
    """Independent check against the original relation, never the candidate's domain."""
    p = problem
    try:

        def valid_id(x):
            return type(x) in (str, int)

        if (
            not isinstance(cert, dict)
            or not isinstance(cert.get("action_ids"), list)
            or not all(map(valid_id, cert["action_ids"]))
        ):
            return False
        if any(cert[k] != v for k, v in p.header().items()):
            return False
        if cert["realizable"] is True:
            if set(cert) != {*p.header(), "realizable", "strategy"} or not isinstance(
                cert["strategy"], list
            ):
                return False
            obligations = p.groups()
            for entry in cert["strategy"]:
                if not all(
                    map(valid_id, [entry["observation"], entry["action"], *entry["worlds"]])
                ):
                    return False
                rows = obligations.pop(entry["observation"])
                if entry["worlds"] != [p.world_ids[i] for i in rows]:
                    return False
                j = p.action_ids.index(entry["action"])
                if any(not (p.allowed_action_bitsets[i] & (1 << j)) for i in rows):
                    return False
            return not obligations
        if cert["realizable"] is not False:
            return False
        if set(cert) != {*p.header(), "realizable", "observation", "exclusions", "conflict"}:
            return False
        if not isinstance(cert["conflict"], list) or not isinstance(cert["exclusions"], list):
            return False
        if not all(map(valid_id, [cert["observation"], *cert["conflict"]])):
            return False
        rows = [p.world_ids.index(w) for w in cert["conflict"]]
        if not 1 <= len(rows) <= len(p.action_ids) or len(rows) != len(set(rows)):
            return False
        if any(p.observation_class[i] != cert["observation"] for i in rows):
            return False
        if [e["action"] for e in cert["exclusions"]] != list(p.action_ids):
            return False
        for j, e in enumerate(cert["exclusions"]):
            if not valid_id(e["world"]) or not valid_id(e["action"]):
                return False
            i = p.world_ids.index(e["world"])
            if i not in rows or (p.allowed_action_bitsets[i] & (1 << j)):
                return False
        return all(p.intersection(i for i in rows if i != r) for r in rows)
    except (KeyError, IndexError, TypeError, ValueError):
        return False


def check_uniformity(masks, observations, k, *, exhaustive=True):
    """Convenience for an explicit finite table, with no claim about a larger domain."""
    if type(k) is not int or k < 1:
        raise ValueError("expected a positive action count")
    masks = tuple(masks)
    p = Problem(
        range(len(masks)),
        range(k),
        observations,
        masks,
        ("table row",) * len(masks),
        exhaustive,
        "explicit table",
    )
    return solve(p)


def combine(entries):
    """Conjoin relations from multiple entry points on a shared, pinned action space.

    Each input is (entry ID, shared group, Problem). Disjoint row IDs preserve
    repeated worlds, while equal observations force the very same action.
    """
    entries = list(entries)
    if not entries:
        raise ValueError("empty shared group")
    _, group, first = entries[0]
    ids = set()
    worlds, observations, masks, proofs = [], [], [], []
    for entry, g, p in entries:
        if (
            not entry
            or entry in ids
            or not group
            or group != g
            or p.action_ids != first.action_ids
            or p.reference_binding != first.reference_binding
        ):
            raise ValueError("unbound or incompatible entry")
        ids.add(entry)
        for w, z, m, proof in zip(
            p.world_ids, p.observation_class, p.allowed_action_bitsets, p.admissibility_proofs
        ):
            worlds.append(canonical([entry, w]))
            observations.append(z)
            masks.append(m)
            proofs.append(proof)
    return Problem(
        worlds,
        first.action_ids,
        observations,
        masks,
        proofs,
        True,
        digest([group, first.reference_binding]),
    )
