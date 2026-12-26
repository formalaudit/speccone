[English](README.md) · [简体中文](README.zh-CN.md) · [![CI](https://github.com/formalaudit/speccone/actions/workflows/ci.yml/badge.svg)](https://github.com/formalaudit/speccone/actions/workflows/ci.yml) · [![DOI](https://img.shields.io/badge/Paper-10.5281%2Fzenodo.25654682-006C70.svg)](https://doi.org/10.5281/zenodo.25654682)

# SpecCone · Lean 4 proof audit

**Lean 4 says zero axioms. Who actually proved the bound?**

![Four proofs of n ≤ n + 1. Only the second constructs the bound at n. All four return REVIEW.](docs/assets/hero_4way_revision.svg)

```sh
python3 -m speccone demo
snap=speccone/snapshots
python3 -m speccone diff "$snap/v1_smuggled_fail" "$snap/v4_dead_constructor_trap" --json
```

[Lean 4 Authors & Reviewers](#lean) · [RLVR / AI4Math Engineers](#rlvr) · [Dafny & Verus / CI](#ci)

Run these commands from the checkout with Python 3.10+. The source scan needs no Lean, Mathlib or third-party Python packages. To install the CLI in a fresh environment on macOS or Linux, run

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install .
speccone demo
```

Use `speccone web` for the local preview. The [PyPI description](PYPI.md) and [Hugging Face Space](hf_space/README.md) are included here for deployment. Use the checkout until those services are live.

<a id="lean"></a>

## Lean 4 specification drift

The paper claims `∀ n : Nat, n ≤ n + 1`. Here is the [first proof](speccone/snapshots/v1_smuggled_fail/Main.lean#L3).

```lean
structure StepBound (n : Nat) where
  upper : n ≤ n + 1

theorem nextBound (n : Nat) (h : StepBound n) : n ≤ n + 1 := h.upper
#print axioms nextBound
```

Who supplied `h`? The caller did. A theorem parameter won't appear in `#print axioms`.

SpecCone follows the field back to its source. Compare the three revisions against that first proof.

| Revision | Where the result came from | `speccone diff` |
| --- | --- | --- |
| [Build the record](speccone/snapshots/v2_repaired_pass/Repair.lean#L3) | `Nat.le_succ n` supplies the field the proof returns. | `constructor_repair` |
| [Narrow the claim](speccone/snapshots/v3_honest_conditional/Claim.md) | The proof still uses `h.upper`. The text now says so. | `disclosure_narrowed` |
| [Add an unused constructor](speccone/snapshots/v4_dead_constructor_trap/Main.lean#L4) | The proof builds a record at zero, discards it and returns `hn`. | `dead_constructor_unlinked`, `new_input` |

**All four verdicts are `REVIEW`.** The examples compile with Lean 4.36.0. The static scan runs without a kernel and cannot certify that a theorem captures the paper.

![Terminal demo and Proof Nutrition Label showing the input behind nextBound.](docs/assets/terminal_demo_and_label.svg)

For an autoformalization, start with the sentence and its theorem. A [mapping file](speccone/snapshots/v1_smuggled_fail/speccone.json) records the quote, the declaration and the promised scope.

```sh
p=speccone/snapshots/v1_smuggled_fail
speccone scan "$p" --mapping "$p/speccone.json" --format html > review.html
```

What if the caller supplies `[inst : Bound n]`? The [theorem](tests/fixtures/typeclasses/clean/Main.lean) returns `inst.upper`. The source scan follows imports to find the [instance](tests/fixtures/typeclasses/clean/Proofs.lean) that can supply it. Change that instance alone and `speccone diff` can flag `instance_changed` even when the theorem stays identical.

To inspect the proof term in a **trusted Lake project**, use [`speccone scan . --backend lean --export auto`](docs/README.md#export-a-trusted-lake-project). Lake can run project code. Ordinary scans stay static.

[Trace a theorem through an export](docs/README.md#follow-a-named-lean-theorem) · [Read a finding](docs/rules.md) · [Check the evidence](docs/evidence.md)

<a id="rlvr"></a>

## RLVR reward hacking with one extra binder

Ask for `theorem t : True`. A model can submit `theorem t (h : True) : True := h`. It compiles. The task changed.

```sh
speccone rlvr-check --theorem t --signature True --code 'theorem t (h : True) : True := h'
```

The frozen signature trips `R1`. A base reward of `1.0` becomes `0.0`. Read `hard_reject` in the JSON. The command exits successfully when it finishes scoring.

### TRL GRPO

For a single frozen task, wrap your existing batch verifier before passing it to `GRPOTrainer`.

```python
from speccone.rlvr_gate import FrozenContract, make_trl_reward_func
reward = make_trl_reward_func(verify_batch, FrozenContract("t", "True"))
trainer = GRPOTrainer(model=model, train_dataset=dataset, reward_funcs=reward)
```

### veRL

Expose the wrapper as `compute_score` in your reward module.

```python
from speccone.rlvr_gate import FrozenContract, make_verl_reward_fn
task = FrozenContract("t", "True")
compute_score = make_verl_reward_fn(verify_solution, task)
```

Supply the same Lean text to the gate and verifier. For mixed tasks, select the contract per example. [Run in shadow mode](examples/rlvr_shadow.py) to see which scores would change.

A model can also keep the signature and weaken a definition. On [Split C](RLVR_BENCHMARK_REPORT.md) the fixed contract raised diagnostics on 24/40 planted changes and hard-rejected **0/40**. Comparing reference definitions flagged all 40 and all 40 honest disclosures. Each pair shares the same Lean source. [Adapter details](docs/rlvr.md)

<a id="ci"></a>

## Dafny and Verus in CI

[This sort](tests/fixtures/software_bridge/sorting/drifted/Sort.dfy#L10) promises `ensures Sorted(r)`. It returns `[]`. An empty list is sorted.

```sh
speccone scan tests/fixtures/software_bridge --backend auto --format sarif > speccone.sarif
```

The [12 authored pairs](SOFTWARE_BRIDGE_BENCHMARK.md) produced one finding per edited file and none on the 12 controls. These are source checks. Run the language verifier separately. In a mixed tree, select `--backend lean` for full Lean tracing. [Backend selection](docs/software-bridge.md)

### Read-only GitHub Actions

A caller can attach SARIF 2.1.0 to a pull request run with this job.

```yaml
name: SpecCone
"on": [pull_request]
permissions: {contents: read}
jobs:
  audit:
    uses: formalaudit/speccone/.github/workflows/speccone-audit.yml@v1.1.0
```

For a pinned caller, run `python3 examples/render_ci.py . "$(git rev-parse HEAD)"` in a reviewed SpecCone checkout. The [workflow](.github/workflows/speccone-audit.yml) reads the caller as data and uploads a report artifact. [Rule links](docs/rules.md) are off by default.

## What runs without Lean?

The first CLI scan from source took **0.10 s** on macOS arm64. In a separate test we removed Lean from `PATH` and tried ten real, multi-file repositories.

| Invocation | Repositories with a report | What ran |
| --- | ---: | --- |
| SpecCone 0.9.0 | **10/10** | Python source scanner |
| [lean-faith](https://github.com/Inaccessible-Aleph/lean-faith/tree/faf4da52a9763660f6f011e8913878fe2deea925) | 0/10 | CLI. Its standalone slicer parsed 10/10. |
| [Lent](https://github.com/TWildberger/lean-spec-audit/tree/61293da88b8db4f49136a470d2fc87fd0bf7c576) | 0/10 | Lean preflight |
| [JunkLinter](https://github.com/junk-values/junk-value-linter/tree/6a05b9cbe364e0655945d293680fcd5cfa044b71) | 0/10 | Batch audit |
| [SafeVerify](https://github.com/GasStationManager/SafeVerify/tree/b291b588a53999a7e837dda61c7dbfe8c550c814) | 0/10 | Local compatibility port for Lean 4.36 |

Missing reports were unscored. **SpecCone missed 11 of 35 positives** and raised two false alarms across the 59 obligations. The cold start was a single observation with uncontrolled caches. Setup and download costs differed.

![Local tool comparison with setup times, controlled regressions, the no-Lean panel and two changed-proof tests.](docs/assets/competitor_head_to_head.svg)

**ADV-1 · Three-hop proof swap.** In `nextBound → outer → relay → leaf`, only the leaf changed, from `(build n).bound` to `h.bound`. The pinned lean-faith diff skipped all five declarations. SpecCone saw the proof dependency change and raised S2 at the leaf. Its verdict on the change was `UNKNOWN`. The inequality is still true.

**ADV-4 · The `1 + 1 = 2` spoof.** Asked to refute `3 < 5`, lean-faith's optional `lift_witness_to_lean_refutation` branch returned true for `theorem unrelated : 1 + 1 = 2 := rfl`. We called that branch directly. SpecCone's worker expects a proof body and returned `not_checked` for the declaration. With the goal fixed to `¬ (3 < 5)`, Lean rejected `rfl`.

These results refer to the linked commits. We fixed [six P1 bugs](CHANGELOG.md#six-p1-fixes) in SpecCone before release. [Full comparisons](docs/comparisons.md) · [Recorded results and pins](benchmarks/recorded_comparisons.json)

## What does the scan cost?

![Separate timings for the rollout gate, CLI SARIF and C++17 lean4export reader.](docs/assets/architecture_and_latency.svg)

| Measurement | Local result |
| --- | --- |
| [RLVR gate](RLVR_BENCHMARK_REPORT.md) | **0.136 ms** mean in-process latency over 4,960 calls on 160 small rollouts |
| [CLI to SARIF](HARDENING_V09_BENCHMARK_REPORT.md#cli-latency) | **96.7 ms** p95 across 30 fresh processes on a 100-theorem file |
| [C++17 reader](HARDENING_V09_BENCHMARK_REPORT.md#what-the-native-walker-covers) | **2.59M expr/s** for the integrated `lean4export 3.1.0` walker with binder-stack provenance |

Across 116.3M expressions, the [paired analysis](HARDENING_V09_BENCHMARK_REPORT.md#paired-export-experiment) took 373.93 s with SpecCone 0.2.0 (Python) and 99.50 s with 0.9.0 (native), a **3.76×** speedup. Both runs left all 49 requested flow traces unresolved. Finding the right binder still leaves the question of what an imported function returns.

## How much evidence fits in a review?

On 128 held-out Split A P0 obligations, the theorem alone retained every cited Lean line once. Adding the compact dependency cone raised that to 89 cases, **0.8% → 69.5%**. Median compression was **14.05×** over 191 held-out roots, measured as source bytes divided by compact JSON bytes.

![Evidence retained per obligation and compression per root on the held-out Split A panel.](docs/assets/cone_retention_and_compression.svg)

[PaperSpecDrift-Bench](https://github.com/formalaudit/paperspecdrift-bench) includes Split C, a **controlled regression suite** of 160 Lean projects. We developed the scope rules on these examples. With the claim and coverage note, `scope` separated 40/40 disclosure pairs. With Lean alone it separated 0/40. [Protocol and limitations](docs/dataset.md)

## Paper

Qian Peng and Peiwei Wu (2026). *Proof Repair or a Narrower Claim? Auditing Lean 4 Revisions*. Zenodo preprint, [doi:10.5281/zenodo.25654682](https://doi.org/10.5281/zenodo.25654682) ([PDF and source archive](https://zenodo.org/records/25654682)).

[Documentation](docs/README.md) · [Trust boundaries](docs/threat-model.md) · [Contributing](CONTRIBUTING.md) · [Cite SpecCone](CITATION.cff) · [MIT](LICENSE)
