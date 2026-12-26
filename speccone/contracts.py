"""Auditor-owned directed targets. A provider never supplies replay metadata."""

from __future__ import annotations

import re
from dataclasses import asdict, dataclass
from typing import Callable

from .canonical import POLICY, digest, identity, sha
from .export_ir import TRUSTED
from .receipts import axiom_report, names

DIRECTIONS = {
    "W1": {"empty_slice", "required_existence", "admissible_counterexample"},
    "W2": {"fixed_policy", "all_admitted_causal", "exists_uniform_policy"},
    "W3": {"paper_subset_lean", "lean_subset_paper", "per_output", "exists_output"},
    "W4": {"removable", "strict_enlargement", "collapse", "required_nontriviality"},
    "scope": {"coverage", "disclosure"},
}


@dataclass(frozen=True)
class Contract:
    snapshot_id: str
    root_name: str | None
    clause_path: str
    kind: str
    direction: str
    reference: str
    expected_goal: str
    binder_scope: str
    shared_group: str = ""
    material: bool = False
    polarity: str = "positive"
    allowed_observations: tuple[str, ...] = ()
    representation: str = ""
    provenance: str = "unreviewed"

    def __post_init__(self):
        if (
            not isinstance(self.allowed_observations, (tuple, list))
            or not all(isinstance(value, str) for value in self.allowed_observations)
            or type(self.material) is not bool
            or not isinstance(self.shared_group, str)
        ):
            raise ValueError("invalid contract context")
        if self.direction not in DIRECTIONS.get(self.kind, ()):
            raise ValueError("unknown directed obligation")
        if self.polarity not in ("positive", "negative"):
            raise ValueError("expected a fixed proof polarity")
        if not all(
            isinstance(s, str) and s.strip()
            for s in (self.snapshot_id, self.clause_path, self.reference, self.binder_scope)
        ):
            raise ValueError("incomplete contract")
        if self.kind != "scope" and (not self.expected_goal.strip() or not self.root_name):
            raise ValueError("missing proof target")
        object.__setattr__(self, "allowed_observations", tuple(self.allowed_observations))

    @property
    def id(self):
        return digest(asdict(self))

    def obligation(self, claim_id):
        return identity(
            "obligation_id",
            claim_id=claim_id,
            contract_hash=self.id,
            direction=self.direction,
            shared_group=self.shared_group,
            binder_scope_hash=digest(self.binder_scope),
        )


@dataclass(frozen=True)
class ProtectedTarget:
    contract: Contract
    claim_id: str
    root_type_hash: str
    definition_closure_hash: str
    trusted_env_hash: str
    toolchain_pin: str
    checker_build_hash: str
    proof_name: str
    reference_signature: str
    proof_closure_digest: str

    @property
    def refute_name(self):
        return self.proof_name

    def expected(self, proof_body):
        c = self.contract
        if c.kind == "scope" or not c.expected_goal or c.provenance == "unreviewed":
            raise ValueError("no approved atomic target")
        if (
            not isinstance(proof_body, bytes)
            or not proof_body.strip()
            or not all(vars(self).values())
            or not re.fullmatch(r"[a-f0-9]{64}", self.proof_closure_digest)
            or not re.fullmatch(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*", self.proof_name)
        ):
            raise ValueError("empty proof or target pin")
        goal = digest(c.expected_goal)
        pins = dict(
            obligation_id=c.obligation(self.claim_id),
            trusted_env_hash=self.trusted_env_hash,
            root_name=c.root_name,
            root_type_hash=self.root_type_hash,
            definition_closure_hash=self.definition_closure_hash,
            proof_closure_digest=self.proof_closure_digest,
            refute_name=self.refute_name,
            expected_goal_hash=goal,
            actual_goal_hash=goal,
            proof_hash=sha(proof_body),
            axiom_policy_hash=digest(sorted(TRUSTED)),
            checker_build_hash=self.checker_build_hash,
        )
        return dict(
            schema="lsa.receipt/2.1",
            **pins,
            receipt_key=identity("receipt_key", **pins),
            proof_name=self.proof_name,
            clause_path=c.clause_path,
            contract_id=c.id,
            snapshot_id=c.snapshot_id,
            closed_context=c.binder_scope,
            expected_type=c.expected_goal,
            actual_type=c.expected_goal,
            type_comparison="exact",
            toolchain_pin=self.toolchain_pin,
            reference_signature=self.reference_signature,
            policy_pin=pins["axiom_policy_hash"],
            checked_artifact_hash=digest([self.proof_name, c.id, pins["proof_hash"]]),
        )


@dataclass(frozen=True)
class ReplayResult:
    status: str
    reason: str
    contract_id: str
    obligation_id: str
    receipt: dict | None = None


def replay(target: ProtectedTarget, proof_body: bytes, checker: Callable | None = None):
    """The only authority is an independently provisioned checker in the trusted process.

    The callback receives an immutable target and bytes. Its job includes isolation,
    synthesizing the declaration and rechecking the complete proof closure.
    """
    c = target.contract

    def result(status, reason, raw=None):
        return ReplayResult(status, reason, c.id, c.obligation(target.claim_id), raw)

    try:
        from .neurosymbolic.protocol import validate_lean

        expected = target.expected(proof_body)
        validate_lean("example : (" + c.expected_goal + ") := " + proof_body.decode("utf-8"))
        if checker is None:
            return result("not_checked", "no independent checker configured")
        raw = checker(target, proof_body)
    except (TimeoutError, NotImplementedError, OSError, ValueError) as exc:
        return result("not_checked", str(exc))
    if not isinstance(raw, dict) or any(raw.get(k) != v for k, v in expected.items()):
        return result("not_checked", "stale or mismatched target, environment, context or proof")
    if not set(POLICY["receipt_requires"]).issubset(raw):
        return result("not_checked", "incomplete receipt")
    axioms = raw["reachable_axioms"]
    if not isinstance(axioms, list) or not all(isinstance(x, str) for x in axioms):
        return result("not_checked", "invalid axiom inventory")
    if set(axioms) - TRUSTED or raw["independent_replay_result"] == "rejected":
        return result("rejected", "axiom policy or replay failure", raw)
    if raw["unresolved_constants"] != [] or raw["independent_replay_result"] != "accepted":
        return result("not_checked", "incomplete independent replay")
    try:
        if names(axioms) != axiom_report(target.refute_name, raw.get("axiom_report")):
            raise ValueError("inconsistent axiom inventory")
    except ValueError as exc:
        return result("not_checked", str(exc))
    if c.shared_group and c.polarity == "positive":
        witness = raw.get("shared_witness_hash")
        if not isinstance(witness, str) or not re.fullmatch("[0-9a-f]{64}", witness):
            return result("not_checked", "shared witness not bound")
    return result("verified", c.polarity + "_receipt", raw)
