# Checking a Lean rollout

A reward for a shorter theorem can teach a model to add the conclusion to its own premises. Freeze the public theorem and all its binders before generating an answer. Give SpecCone the whole proposed Lean source, including any helper definitions the model can change.

```python
from speccone.rlvr_gate import FrozenContract, RLVRSpecGate

reference = "theorem bound (n : Nat) : n ≤ n + 1 := Nat.le_succ n"
task = FrozenContract.from_reference(reference, "bound")
other = "theorem bound (n : Nat) (h : n ≤ n + 1) : n ≤ n + 1 := h"
gate = RLVRSpecGate()
batch = gate.filter_batch([reference, other], task, base_rewards=[0.8, 0.8])
assert batch.rewards == [0.8, 0.0]
assert batch.decisions[1].hard_reject
assert "R1" in batch.decisions[1].codes
```

A frozen signature is a lexical contract. It retains binders, names and indices. A consistent binder rename can break the lock. A changed imported definition can preserve it. To inspect selected local definitions, pass `compare_definitions=["Study.Accept"]` to `from_reference` with a reference that declares that name. Definition differences are advisory. Neither a preserved signature nor a positive reward establishes that Lean accepts a proof.

Use the [shadow observer](../examples/rlvr_shadow.py) to count proposed decisions while preserving the caller's scores. It keeps aggregate rule counts and latency buckets. Skipped, oversized and invalid inputs are counted separately from scored inputs.

For a rollout that imports a local class, pass trusted companion text with `gate.score_rollout(code, task, local_sources={"Defs.lean": defs, "Proofs.lean": proofs})`. Keep all model edits in `code`, which occupies `Main.lean`. The files share the character, token and declaration limits. A missing instance (R2) or a forwarded proof field (R3) prompts review. Neither triggers a hard rejection. Scoring never runs Lake.

## CLI

```sh
speccone rlvr-check candidate.lean --theorem bound --signature '(n : Nat) : n ≤ n + 1'
printf '%s\n' 'theorem t : True := by sorry' | speccone rlvr-check - --theorem t --signature True
speccone rlvr-check --code 'theorem t : False → False := id' --mode shaping --base-reward 0.8
```

The command accepts one file, inline text or standard input and always emits JSON on success. A completed decision exits 0, including a hard rejection. Read `hard_reject`, `reward`, `codes` and the individual `findings`. Paths within a finding describe source dependencies. Input errors exit 2. Files and piped bytes must decode as UTF-8, with an optional initial byte-order mark. In a Lean `module`, expose the target with `public theorem` or a `public section`. A private target cannot satisfy a public contract. The default base reward of 1 illustrates the filter. Feed the pipeline's independently computed score into real runs.

## Rules and reward effects

| Code | Review question |
| --- | --- |
| R0 | Is there a hole, new axiom, banned token, compiler shortcut or uncertain syntax? |
| R1 | Is the expected public export present exactly once, with its body, frozen type and any required anchors? |
| R2 | Is an input apparently impossible, or does a new record lack a visible construction? |
| R3 | Does the proof project a field of a premise, possibly through local helpers? |
| R4 | Does reflexivity only equate or unfold propositions? |
| R5 | Is the specification reduced to a tiny carrier, a constant or an unused argument? |
| R6 | Does a choice depend on an input when the task calls for one shared witness? |

R0 and R1 combine hard policy violations and advisories. Use the `hard` flag on each finding. In strict mode hard violations zero the reward and other findings preserve it. Shaping subtracts at most 0.05 once per flagged, unblocked sample by default. Both modes require finite, nonnegative scores. No outcome increases the score. Mark a uniform-choice task with `--uniform` or `FrozenContract(..., uniform=True)` only when the task requires it.

The default limits are 65,536 characters, 16,384 tokens and 512 declarations. Route `RolloutTooLarge` to a separate queue. A prefix may omit a changed theorem. Custom Python rules, reference text and prompt-to-contract selection must come from the operator.

## Adapters and evaluation

`make_trl_reward_func` wraps a batched reward function and preserves skipped `None` values. `make_verl_reward_fn` wraps a scalar or mapping-valued score and preserves auxiliary metrics. Both support asynchronous callbacks. Supply a trusted extractor for nonstandard message layouts. `rerank_best_of_n` removes hard rejects before stable sorting, including zero-score ties. These are callback adapters. No trainer library is imported.

Run `OMP_NUM_THREADS=1 pytest -q tests/test_rlvr_gate.py tests/test_rlvr_corpus.py` for API tests and the 160 bundled rollouts. The [benchmark](../RLVR_BENCHMARK_REPORT.md) reports the original timing and additional external controls. A disclosed and an undisclosed claim can have byte-identical source. Use the [document-assisted check](dataset.md) when that distinction matters.
