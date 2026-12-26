"""A source policy filter. A pass preserves an existing score, never verifies Lean."""

from __future__ import annotations

import hashlib
import json
import math
from collections import Counter
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field

from ._rules import STANDARD_AXIOMS, Finding, check_source
from ._syntax import DEFS, THEOREMS, Declaration, Tokens, normalize_signature, parse


def _digest(ts: Tokens) -> str:
    # Length boundaries matter, e.g. "a b" and "ab" have different hashes.
    return hashlib.sha256(json.dumps(ts, separators=(",", ":")).encode()).hexdigest()


def _names(values: Iterable[str]) -> frozenset[str]:
    if isinstance(values, str):
        raise TypeError("expected a collection of names, not one string")
    names = frozenset(values)
    if any(not isinstance(x, str) or not x or any(c.isspace() for c in x) for x in names):
        raise ValueError("expected nonempty individual names")
    return names


@dataclass(frozen=True, slots=True)
class FrozenContract:
    """Build once from trusted task metadata. Names match fully qualified exports.

    signature is the full header, its suffix after the theorem name, or the result
    type when there are no binders. Reference definitions are advisory snapshots.
    The allowlist concerns existing constants. It cannot authorize new axioms.
    """

    theorem_name: str | None = None
    signature: str | None = None
    allowed_axioms: frozenset[str] = STANDARD_AXIOMS
    banned_tokens: frozenset[str] = frozenset()
    required_anchors: frozenset[str] = frozenset()
    pre_existing_structures: frozenset[str] = frozenset()
    uniform: bool = False
    reference_definitions: tuple[Declaration, ...] = ()
    enforce_anchors: bool = False
    _header: Tokens | None = field(default=None, init=False, repr=False)
    signature_hash: str | None = field(default=None, init=False)

    def __post_init__(self):
        for key in (
            "allowed_axioms",
            "banned_tokens",
            "required_anchors",
            "pre_existing_structures",
        ):
            object.__setattr__(self, key, _names(getattr(self, key)))
        if self.theorem_name is not None:
            _names([self.theorem_name])
        if self.signature is not None:
            if not self.theorem_name:
                raise ValueError("a signature requires a theorem_name")
            header = normalize_signature(self.signature)
            object.__setattr__(self, "_header", header)
            object.__setattr__(self, "signature_hash", _digest(header))
        refs = tuple(self.reference_definitions)
        if any(not isinstance(d, Declaration) or d.kind not in DEFS for d in refs):
            raise TypeError("use FrozenContract.from_reference for definition snapshots")
        object.__setattr__(self, "reference_definitions", refs)

    @classmethod
    def from_reference(
        cls,
        lean_code: str,
        theorem_name: str,
        *,
        compare_definitions: Iterable[str] = (),
        **options,
    ) -> FrozenContract:
        """Freeze a trusted theorem and optionally compare named predicate bodies."""
        src = parse(lean_code)
        if src.problem:
            raise ValueError(src.problem)

        def one(name, kinds):
            matches = [d for d in src.declarations if d.name == name]
            if len(matches) != 1 or matches[0].kind not in kinds:
                raise ValueError(f"expected one trusted declaration of {name}")
            return matches[0]

        target = one(theorem_name, THEOREMS - {"example"})
        if not target.result or target.hidden:
            raise ValueError("the reference must have an explicit theorem type")
        refs = tuple(one(n, DEFS) for n in sorted(_names(compare_definitions)))
        # Use the original tokens directly. Re-lexing a reconstructed string
        # could fuse unusual operators, or change a quoted identifier.
        obj = cls(theorem_name, reference_definitions=refs, **options)
        object.__setattr__(obj, "signature", " ".join(target.header))
        object.__setattr__(obj, "_header", target.header)
        object.__setattr__(obj, "signature_hash", _digest(target.header))
        return obj


@dataclass(frozen=True, slots=True)
class GateContext:
    lean_code: str
    contract: FrozenContract
    tokens: Tokens
    declarations: tuple[Declaration, ...]


CustomRule = Callable[[GateContext], Finding | Iterable[Finding] | None]


@dataclass(frozen=True, slots=True)
class GateDecision:
    reward: float
    base_reward: float
    findings: tuple[Finding, ...]
    hard_reject: bool
    advisory_penalty: float
    signature_hash: str | None

    @property
    def codes(self) -> tuple[str, ...]:
        return tuple(dict.fromkeys(f.rule for f in self.findings))

    @property
    def advisories(self) -> tuple[Finding, ...]:
        return tuple(f for f in self.findings if not f.hard)

    @property
    def rejections(self) -> tuple[Finding, ...]:
        return tuple(f for f in self.findings if f.hard)


@dataclass(frozen=True, slots=True)
class BatchGateReport:
    decisions: tuple[GateDecision, ...]

    @property
    def rewards(self) -> list[float]:
        return [d.reward for d in self.decisions]

    @property
    def rejected_count(self) -> int:
        return sum(d.hard_reject for d in self.decisions)

    @property
    def rule_counts(self) -> dict[str, int]:
        return dict(Counter(code for d in self.decisions for code in d.codes))


class RolloutTooLarge(ValueError):
    """Route this candidate to a separate queue. No prefix has been scored."""


def _nonnegative(value, label):
    x = float(value)
    if not math.isfinite(x) or x < 0:
        raise ValueError(f"{label} must be finite and nonnegative")
    return x


_DEFAULT = FrozenContract()


class RLVRSpecGate:
    """Stateless per call. Custom rules are trusted synchronous Python callbacks."""

    def __init__(
        self,
        mode: str = "strict",
        custom_rules: Iterable[CustomRule] = (),
        *,
        advisory_penalty: float | None = None,
        max_chars: int = 65536,
        max_tokens: int = 16384,
    ):
        if mode not in ("strict", "shaping"):
            raise ValueError("mode must be strict or shaping")
        if type(max_chars) is not int or max_chars < 1:
            raise ValueError("max_chars must be a positive integer")
        if type(max_tokens) is not int or max_tokens < 1:
            raise ValueError("max_tokens must be a positive integer")
        self.max_tokens = max_tokens
        self.mode = mode
        self.max_chars = max_chars
        self.custom_rules = tuple(custom_rules)
        if not all(callable(x) for x in self.custom_rules):
            raise TypeError("custom_rules must contain callables")
        if advisory_penalty is None:
            advisory_penalty = 0.05 if mode == "shaping" else 0.0
        self.advisory_penalty = _nonnegative(advisory_penalty, "advisory_penalty")
        if mode == "strict" and self.advisory_penalty:
            raise ValueError("advisory penalties require mode='shaping'")

    def score_rollout(
        self,
        lean_code: str,
        contract: FrozenContract | None = None,
        base_reward: float = 1.0,
        *,
        local_sources: Mapping[str, str] | None = None,
    ) -> GateDecision:
        """Optional trusted companion text informs advisories only. No paths are read."""
        if not isinstance(lean_code, str):
            raise TypeError("expected Lean source text")
        if len(lean_code) > self.max_chars:
            raise RolloutTooLarge(f"{len(lean_code)} characters exceeds {self.max_chars}")
        if contract is None:
            contract = _DEFAULT
        if not isinstance(contract, FrozenContract):
            raise TypeError("contract must be a FrozenContract or None")
        base = _nonnegative(base_reward, "base_reward")
        src = parse(lean_code)
        # Bound graph traversal independently of character length.
        if len(src.declarations) > 512 or len(src.tokens) > self.max_tokens:
            raise RolloutTooLarge(f"source exceeds 512 declarations or {self.max_tokens} tokens")
        project = None
        if local_sources or ("class" in src.tokens and "[" in src.tokens):
            from ..parser import Project

            files = dict(local_sources or {})
            if "Main.lean" in files:
                raise ValueError("Main.lean is reserved for the scored rollout")
            if len(files) > 512 or sum(map(len, files.values())) + len(lean_code) > self.max_chars:
                raise RolloutTooLarge("local source context exceeds the rollout budget")
            count, tokens = len(src.declarations), len(src.tokens)
            for text in files.values():
                companion = parse(text)
                count += len(companion.declarations)
                tokens += len(companion.tokens)
                if count > 512 or tokens > self.max_tokens:
                    raise RolloutTooLarge("local source context exceeds the rollout budget")
            if not src.problem:
                try:
                    project = Project({**files, "Main.lean": lean_code})
                except (ValueError, RecursionError):
                    # The rollout lexer still enforces the original hard policy.
                    project = None
        findings, header = check_source(src, contract, project)
        actual = _digest(header) if header is not None else None
        if contract._header is not None and header is not None:
            if actual != contract.signature_hash or header != contract._header:
                findings.append(
                    Finding(
                        "R1",
                        "frozen theorem signature changed",
                        hard=True,
                        declaration=contract.theorem_name,
                    )
                )
        if self.custom_rules:
            context = GateContext(lean_code, contract, src.tokens, src.declarations)
            for rule in self.custom_rules:
                extra = rule(context)
                if extra is None:
                    continue
                for f in (extra,) if isinstance(extra, Finding) else extra:
                    if not isinstance(f, Finding):
                        raise TypeError("custom rules must return Finding objects")
                    findings.append(f)
        hard = any(x.hard for x in findings)
        penalty = min(base, self.advisory_penalty) if findings and not hard else 0.0
        return GateDecision(
            0.0 if hard else base - penalty, base, tuple(findings), hard, penalty, actual
        )

    def filter_batch(
        self,
        rollouts: Sequence[str],
        contract: FrozenContract | Sequence[FrozenContract | None] | None = None,
        base_rewards: Sequence[float] | None = None,
    ) -> BatchGateReport:
        if isinstance(rollouts, str):
            raise TypeError("provide a sequence of rollouts")
        n = len(rollouts)
        if base_rewards is None:
            base_rewards = [1.0] * n
        contracts = (
            [contract] * n if contract is None or isinstance(contract, FrozenContract) else contract
        )
        if len(base_rewards) != n or len(contracts) != n:
            raise ValueError("one base reward and contract per rollout required")
        return BatchGateReport(
            tuple(
                self.score_rollout(text, c, r)
                for text, c, r in zip(rollouts, contracts, base_rewards)
            )
        )
