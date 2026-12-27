# SpecCone · Lean 4 proof audit

[![CI](https://github.com/formalaudit/speccone/actions/workflows/ci.yml/badge.svg)](https://github.com/formalaudit/speccone/actions/workflows/ci.yml)
[![PyPI](https://img.shields.io/pypi/v/speccone.svg)](https://pypi.org/project/speccone/)
[![DOI](https://img.shields.io/badge/Paper-10.5281%2Fzenodo.25654681-006C70.svg)](https://doi.org/10.5281/zenodo.25654681)
[![HF Space](https://img.shields.io/badge/Demo-Hugging%20Face%20Space-FFD21E.svg)](https://huggingface.co/spaces/QianPeng01/speccone-lean4-proof-audit)
[简体中文](README.zh-CN.md)

**Lean reports zero axioms. Did the caller supply the proof?** SpecCone traces a theorem back to its assumptions and shows what changed between revisions.

```sh
pip install speccone && speccone demo
```

[**Try the live demo**](https://huggingface.co/spaces/QianPeng01/speccone-lean4-proof-audit) · Run once with `uvx speccone demo` · Python 3.10+

![Four proofs of n ≤ n + 1. Only the second builds the bound at n.](docs/assets/hero_4way_revision.svg)

[Lean authors & reviewers](#lean) · [RLVR engineers](#rlvr) · [Dafny & Verus maintainers](#ci)

## Review a pull request with v1.2.0

```sh
speccone pr-diff base/ head/ --targets Project.result
speccone prompt-pack head/ --root Project.result --format md
speccone mcp --workspace-root "$PWD"
```

[PR diff](docs/pr-diff.md) shows up to three new findings with source links. It stays advisory unless you pass `--fail-on-new-p0`. For a deeper look, [send one theorem to a reviewer or use the five local MCP tools](docs/mcp.md). In a kernel export, [trace the returned value](docs/export-flow.md) separately from arguments consumed along the way.

On [ten pinned Mathlib projects](docs/mathlib.md), both the S0 error check and the rollout gate had **0 false positives in 1,010 library files**. Across the full trees both found all 10 files containing direct `sorry` uses.

<a name="lean"></a>

## Where did the bound come from?

The paper claims `∀ n : Nat, n ≤ n + 1`. The [first revision](speccone/snapshots/v1_smuggled_fail/Main.lean#L3) takes one more argument.

```lean
structure StepBound (n : Nat) where
  upper : n ≤ n + 1

theorem nextBound (n : Nat) (h : StepBound n) : n ≤ n + 1 := h.upper
#print axioms nextBound
```

The caller supplies the proof in `h.upper`. Lean lists axioms in `#print axioms`, so the parameter `h` stays out of sight.

Compare the first and fourth revisions bundled with the Python package.

```sh
snap=$(python -c 'from importlib.resources import files; print(files("speccone") / "snapshots")')
speccone diff "$snap/v1_smuggled_fail" "$snap/v4_dead_constructor_trap" --json
```

| Change from the first revision | What the theorem returns | `speccone diff` |
| --- | --- | --- |
| [Build the record](speccone/snapshots/v2_repaired_pass/Repair.lean#L3) | `(stepBound n).upper`, built with `Nat.le_succ n` | `constructor_repair` |
| [Narrow the claim](speccone/snapshots/v3_honest_conditional/Claim.md) | Still `h.upper`. The paper now names the premise. | `disclosure_narrowed` |
| [Build a record at zero](speccone/snapshots/v4_dead_constructor_trap/Main.lean#L4) | The caller’s `hn`. The proof discards `stepBound 0`. | `dead_constructor_unlinked`, `new_input` |

To review a paper alongside its proof, [map the quoted claim](speccone/snapshots/v1_smuggled_fail/speccone.json) to its Lean declaration and generate an HTML report.

```sh
p="$snap/v1_smuggled_fail"
speccone scan "$p" --mapping "$p/speccone.json" --format html > review.html
```

### Follow a typeclass across files

[Main.lean](tests/fixtures/typeclasses/clean/Main.lean#L3) takes `[inst : Bound n]` and returns `inst.upper`. SpecCone follows imports to the [`class Bound`](tests/fixtures/typeclasses/clean/Defs.lean#L2) and a candidate [`instance boundAt`](tests/fixtures/typeclasses/clean/Proofs.lean#L3). From the SpecCone checkout, swap the instance in a temporary copy.

```sh
src=tests/fixtures/typeclasses
rev=$(mktemp -d)
cp "$src"/clean/*.lean "$rev/"
cp "$src/variants/Axiom.lean" "$rev/Proofs.lean"
speccone diff "$src/clean" "$rev"
```

The diff reports `instance_changed`. The theorem is identical, but `boundAt` now uses an axiom. Inspect [`local_instances`](docs/evidence.md#local-typeclasses) for the candidates in scope.

For proof terms, run [automatic export](docs/README.md#export-a-trusted-lake-project) at the root of a **trusted Lake project** with Lean 4.36.0.

```sh
speccone scan . --backend lean --export auto --strict-export \
  --lean4export-bin "$(lean --print-prefix)/bin/leanexport"
```

<a name="rlvr"></a>

## Catch a changed theorem before awarding a reward

Ask for `theorem t : True`. The following answer compiles by adding the goal as a premise.

```sh
speccone rlvr-check --theorem t --signature True --code 'theorem t (h : True) : True := h'
```

The extra binder triggers `R1`. Look for `"hard_reject": true` and `"reward": 0.0` in the JSON. Exit code 0 means scoring finished.

### TRL GRPO

Wrap your batch verifier for a single task and pass the reward function to `GRPOTrainer`.

```python
from speccone.rlvr_gate import FrozenContract, make_trl_reward_func
reward = make_trl_reward_func(verify_batch, FrozenContract("t", "True"))
trainer = GRPOTrainer(model=model, train_dataset=dataset, reward_funcs=reward)
```

### veRL

Expose the wrapped verifier as `compute_score` in your reward module.

```python
from speccone.rlvr_gate import FrozenContract, make_verl_reward_fn
task = FrozenContract("t", "True")
compute_score = make_verl_reward_fn(verify_solution, task)
```

Give both checks the same Lean text. For mixed tasks, [select a contract per example](docs/rlvr.md). [Shadow mode](examples/rlvr_shadow.py) shows which scores would change.

<a name="ci"></a>

## Check Dafny and Verus contracts in CI

[This Dafny sort](tests/fixtures/software_bridge/sorting/drifted/Sort.dfy#L10) returns `[]` for every input. It satisfies `ensures Sorted(r)` because an empty sequence is sorted. The contract never asks for the original elements back.

```sh
speccone scan . --backend auto --format sarif > speccone.sarif
```

Save this as `.github/workflows/speccone.yml` to attach a SARIF 2.1.0 report to each pull request run.

```yaml
name: SpecCone
"on": [pull_request]
permissions: {contents: read}
jobs:
  audit:
    uses: formalaudit/speccone/.github/workflows/speccone-audit.yml@v1.2.0
```

The [workflow](.github/workflows/speccone-audit.yml) uploads the report as `speccone-audit-sarif`. For full Lean tracing in a mixed tree, [select `--backend lean`](docs/software-bridge.md).

## Benchmarks

In [PaperSpecDrift-Bench](https://github.com/formalaudit/paperspecdrift-bench), Split C includes 40 pairs with identical Lean source. One claim omits a restriction. Its twin spells it out.

| [Split C check](docs/dataset.md#revision-pairs-and-split-c) | Planted cases flagged | Disclosed twins flagged | Pairs distinguished |
| --- | ---: | ---: | ---: |
| [RLVR, frozen signature](RLVR_BENCHMARK_REPORT.md#split-c-decisions) | 24/40 | 24/40 | 0/40 |
| RLVR, with a reference definition | 40/40 | 40/40 | 0/40 |
| `scope`, Lean only | 39/40 | 39/40 | 0/40 |
| `scope`, with claim and coverage note | 40/40 | 0/40 | **40/40** |

The table counts alerts. Both RLVR settings rejected **0/40** planted cases.

| Review task | Recorded result |
| --- | --- |
| [Keep every cited Lean line](docs/assets/cone_retention_and_compression.svg) on held-out Split A | Adding dependencies raised full line retention from **1/128** to **89/128** obligations. Median compression was **14.05×** across 191 roots. |
| [Find a contract edit](SOFTWARE_BRIDGE_BENCHMARK.md) in Lean, Dafny or Verus | One finding in each of 12 edited files, none in 12 controls. |

### Local timings

| Workload | Result |
| --- | --- |
| [RLVR](RLVR_BENCHMARK_REPORT.md#single-worker-latency), 4,960 calls on 160 short samples | **0.136 ms** mean per call |
| [CLI to SARIF](HARDENING_V09_BENCHMARK_REPORT.md#cli-latency), 30 fresh processes on 100 theorems | **96.7 ms** p95 |
| [C++17 reader](HARDENING_V09_BENCHMARK_REPORT.md#what-the-native-walker-covers), `lean4export 3.1.0` | **2.59 million** expressions/s |
| [Paired analysis](HARDENING_V09_BENCHMARK_REPORT.md#paired-export-experiment), 116.3 million expressions | 373.93 s (0.2.0, Python) → 99.50 s (0.9.0, native). All 49 requested flow traces remained unresolved in both runs. |

## Paper

Qian Peng and Peiwei Wu (2026). [*Proof Repair or a Narrower Claim? Auditing Lean 4 Revisions*](https://doi.org/10.5281/zenodo.25654681). [PDF and source (v2.0.0)](https://zenodo.org/records/25659416)

## Scope & limitations

- Source scans flag places to review. Kernel replay and language verification are separate steps. A reviewer checks that the theorem matches the paper.
- `--export auto` runs `lake`, which can execute project code. Enable it only for trusted projects.
- We used Split C to develop the rules. This controlled regression suite measures performance on known examples only.
- In ADV-7, SpecCone 0.9.0 produced reports for **10/10** repositories without Lean on `PATH`. Across 59 obligations, recall was **24/35** with **2 false positives**.
- See [comparisons](docs/comparisons.md) for commit pins and measurement methods, and the [threat model](docs/threat-model.md) for what each check trusts.

[Field guide](docs/README.md) · [Rules](docs/rules.md) · [Contributing](CONTRIBUTING.md) · [Cite SpecCone](CITATION.cff) · [MIT](LICENSE)
