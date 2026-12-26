#!/usr/bin/env python3
"""Offline shadow observer. Each instance is for one frozen contract and worker.

Caller owns the task, independent verifier, candidate extraction and skip policy.
Only aggregate counters leave the observer. The demo has two synthetic candidates.
"""

import json
import math
from collections import Counter
from time import perf_counter_ns

from speccone.rlvr_gate import FrozenContract, RLVRSpecGate, RolloutTooLarge


class Shadow:
    def __init__(self, task):
        if not isinstance(task, FrozenContract):
            raise TypeError("Supply a trusted frozen contract")
        self.gate = RLVRSpecGate()
        self.task = task
        self.events = Counter()
        self.rules = Counter()
        self.latency = Counter()
        self.delta = 0.0

    def observe(self, code, base):
        self.events["received"] += 1
        if base is None:
            self.events["skipped"] += 1
            return base
        start = perf_counter_ns()
        try:
            result = self.gate.score_rollout(code, self.task, base)
        except RolloutTooLarge:
            self.events["too_large"] += 1
            return base
        except (TypeError, ValueError):
            self.events["invalid"] += 1
            return base
        micros = math.ceil((perf_counter_ns() - start) / 1000)
        # Rounded-up bins keep memory bounded. No code, prompts or task IDs.
        upper = next(
            (b for b in (50, 100, 150, 200, 250, 500, 1000, 2000, 5000, 10000) if micros <= b),
            math.inf,
        )
        self.latency[upper] += 1
        self.events["scored"] += 1
        self.events["would_block"] += int(result.hard_reject)
        self.events["advisory_only"] += int(bool(result.findings) and not result.hard_reject)
        self.events["would_change"] += int(result.reward != base)
        self.delta += result.reward - base
        self.rules.update(result.codes)
        return base

    def dashboard(self):
        count = self.events["scored"]
        out = {
            k: self.events[k]
            for k in (
                "received",
                "skipped",
                "too_large",
                "invalid",
                "scored",
                "would_block",
                "advisory_only",
                "would_change",
            )
        }
        out["would_block_rate"] = self.events["would_block"] / count if count else None
        out["mean_reward_delta"] = self.delta / count if count else None
        out["rules"] = dict(self.rules)
        for q in (50, 95, 99):
            seen, label = 0, None
            for limit, n in sorted(self.latency.items()):
                seen += n
                if seen >= math.ceil(q * count / 100):
                    label = f"<= {limit} us" if math.isfinite(limit) else "> 10000 us"
                    break
            out[f"p{q}_bucket"] = label
        return out


if __name__ == "__main__":
    reference = "theorem t : True := True.intro"
    candidate = "theorem t (h : True) : True := h"
    observer = Shadow(FrozenContract.from_reference(reference, "t"))
    for example in (reference, candidate):
        # The constant is a test input, not a verified reward.
        returned = observer.observe(example, 0.8)
        if returned != 0.8:
            raise RuntimeError("Shadow changed the base score")
    print(json.dumps(observer.dashboard(), indent=2, allow_nan=False))
