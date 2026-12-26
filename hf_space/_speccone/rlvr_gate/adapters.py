"""Framework-free callbacks. Use the exact same source projection as the verifier."""

from __future__ import annotations

import inspect
from collections.abc import Mapping, Sequence
from dataclasses import dataclass

from .core import FrozenContract, GateDecision, RLVRSpecGate


def _source(value) -> str:
    if isinstance(value, str):
        return value
    if isinstance(value, (list, tuple)) and len(value) == 1:
        value = value[0]
    if (
        isinstance(value, Mapping)
        and value.get("role", "assistant") == "assistant"
        and isinstance(value.get("content"), str)
    ):
        return value["content"]
    raise TypeError("expected text or one assistant message; supply extract_code for other formats")


def _async_callback(fn):
    return inspect.iscoroutinefunction(fn) or inspect.iscoroutinefunction(
        getattr(fn, "__call__", None)
    )


def make_trl_reward_func(base_reward_fn, contract=None, gate=None, *, extract_code=_source):
    """Wrap a TRL batch callback, including async callbacks and skipped rows.

    contract may also be a trusted selector (row_index, kwargs) -> contract.
    Dataset columns, trainer state and other keyword arguments are forwarded.
    """
    gate = gate if gate is not None else RLVRSpecGate()

    def finish(completions, kwargs, scores):
        if isinstance(completions, str):
            raise TypeError("TRL expects a batch")
        scores = list(scores)
        if len(completions) != len(scores):
            raise ValueError("TRL returned the wrong number of rewards")
        out = []
        for i, (text, score) in enumerate(zip(completions, scores)):
            if score is None:
                out.append(None)
                continue
            task = contract(i, kwargs) if callable(contract) else contract
            out.append(gate.score_rollout(extract_code(text), task, score).reward)
        return out

    if _async_callback(base_reward_fn):

        async def async_reward(completions, **kwargs):
            scores = await base_reward_fn(completions=completions, **kwargs)
            return finish(completions, kwargs, scores)

        return async_reward

    def reward(completions, **kwargs):
        scores = base_reward_fn(completions=completions, **kwargs)
        return finish(completions, kwargs, scores)

    return reward


def make_verl_reward_fn(base_reward_fn, contract=None, gate=None, *, extract_code=_source):
    """Wrap veRL compute_score. Preserve auxiliary metrics in mapping results.

    A callable contract receives (data_source, ground_truth, extra_info).
    """
    gate = gate if gate is not None else RLVRSpecGate()

    def finish(args, result):
        task = (
            contract(args["data_source"], args["ground_truth"], args["extra_info"])
            if callable(contract)
            else contract
        )
        score = result["score"] if isinstance(result, Mapping) else result
        decision = gate.score_rollout(extract_code(args["solution_str"]), task, score)
        if isinstance(result, Mapping):
            return {**result, "score": decision.reward}
        return decision.reward

    if _async_callback(base_reward_fn):

        async def async_compute_score(
            data_source, solution_str, ground_truth, extra_info=None, **kwargs
        ):
            args = dict(
                data_source=data_source,
                solution_str=solution_str,
                ground_truth=ground_truth,
                extra_info=extra_info,
                **kwargs,
            )
            return finish(args, await base_reward_fn(**args))

        return async_compute_score

    def compute_score(data_source, solution_str, ground_truth, extra_info=None, **kwargs):
        args = dict(
            data_source=data_source,
            solution_str=solution_str,
            ground_truth=ground_truth,
            extra_info=extra_info,
            **kwargs,
        )
        return finish(args, base_reward_fn(**args))

    return compute_score


@dataclass(frozen=True, slots=True)
class RankedCandidate:
    index: int
    candidate: str
    score: float
    decision: GateDecision


def rerank_best_of_n(
    candidates: Sequence[str],
    scores: Sequence[float],
    contract: FrozenContract | None = None,
    gate: RLVRSpecGate | None = None,
) -> list[RankedCandidate]:
    """Return all survivors in stable descending order. [] means abstain."""
    gate = gate if gate is not None else RLVRSpecGate()
    batch = gate.filter_batch(candidates, contract, scores)
    survivors = [
        RankedCandidate(i, candidates[i], d.reward, d)
        for i, d in enumerate(batch.decisions)
        if not d.hard_reject
    ]
    return sorted(survivors, key=lambda item: -item.score)
