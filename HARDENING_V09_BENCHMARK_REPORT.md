# SpecCone 0.9.0 hardening and benchmark report

26 December 2026 · local pre-v1 build · Apple M4 Max · macOS 26.5.2 arm64 · CPython 3.13.5 · Apple clang 16.0.0 · simdjson 4.6.4 · one worker · `OMP_NUM_THREADS=1`

**The matched source-plus-export analysis ran 3.758× faster. The number of unknown traces fell by zero.** The 10-second guard never fired in either run. All 49 requested traces encountered an analysis boundary. The new reader resolved lexical binder sites without changing the completeness rules for interprocedural provenance.

**On Split C, the opt-in document-assisted check flagged all 40 undisclosed mutations and identified disclosure in all 40 twins.** The four-file version flagged 39 mutations and the same 39 disclosed twins. The rules were developed and refined on this synthetic suite. These results measure regression behavior. No independent accuracy or competitive superiority claim follows.

## Paired export experiment

[Baseline observations](benchmarks/paired-020.json) · [Native observations](benchmarks/paired-090.json) · [Driver](benchmarks/paired.py) · [Pair and census checks](benchmarks/summary.py)

The two runs covered the same 23 snapshots, 126 named roots, 116,308,735 expression records and 958,811 declarations. The driver checked project and compressed export pins against the reference inventory, with frozen root selection from `JOINED_IR_TRIALS.json`. All roots were present. The native decompressed SHA-256 and 15 other census fields agreed with the independent reference walker on all 23 inputs, for 368 equal fields. Matching the saved bytes does not authenticate the association between a source revision and its export.

| Measure | 0.2.0 Python | 0.9.0 native |
|---|---:|---:|
| Source construction and export loading, seconds | 229.549630 | 67.880751 |
| Timed analysis, seconds | 373.931077 | 99.497947 |
| Expression records per second, full timed analysis | 311,043 | 1,168,956 |
| Roots present | 126 | 126 |
| Flow requested | 49 | 49 |
| Flow unrequested | 77 | 77 |
| Unknown among all roots | 49/126 (38.89%) | 49/126 (38.89%) |
| Unknown among requested traces | 49/49 | 49/49 |
| Completed may-flow traces | 0 | 0 |
| Trace timeouts | 0 | 0 |
| Projection events with nonempty origins | 7,278 | 7,278 |

Elapsed time fell by 274.433130 seconds. The ratio of aggregate times is 3.758178815×. Per-root status, flow state, reason counts, projection-event digests and warning locations agreed across both runs. The status counts keep unrequested roots separate from completed traces. Projection events from a partial trace remain useful for inspection.

The clock starts with source project construction and includes stream loading, reverse indexing, the analyzer and the requested traces. It stops before output serialization. Both arms apply the same source-symbol boundary, 40,000-step evaluation budget, field path limit of 16 and 10-second per-trace ceiling. The baseline harness wrapped 0.2.0 with per-trace memoized value hashes. The new immutable flow values cache their own hashes. The ratio measures the combined version and backend change. It does not isolate the speed of a single C++ routine. Archive extraction, inventory validation, building the accelerator, full ledger and Merkle digest generation, independent checking and startup are outside this clock. Each arm ran once, serially. Host load and filesystem caching can affect timings. The earlier historical time of 352.954 seconds is a separate measurement.

### What the native walker covers

The integrated subprocess took 44.941876 seconds (2,587,981 records/s). It reported 25.664598 seconds for parsing and 18.219869 seconds for traversal and column output. The subprocess wall clock includes additional startup and handoff time. The walker resolved 3,693,532 lexical projection-site/binder pairs, indexed 1,058,293 reverse constructor edges and found zero unbound variable occurrences. The original 3.746 million records/s measured a standalone census over 635,378,553 records. The integrated path additionally validates records and writes the columns and indices consumed by Python. The two rates concern different workloads.

| Unknown reason | Roots affected |
|---|---:|
| Call across the project boundary | 49 |
| Unresolved higher-order application | 47 |
| Field path depth exhausted | 6 |
| Partial application | 4 |
| Evaluation budget exhausted | 3 |

Reasons overlap. Lexical binding identifies a receiver within a term. It cannot tell which value an arbitrary imported function returns or how that value reaches the final result. Promoting a partial trace on the strength of a lexical match would hide this distinction. The highest-coverage next experiment would add checked summaries for frequent boundary calls, measure each summary's effect and retain unknowns at unsupported calls.

## Split C

[All 480 predictions in three arms](benchmarks/split-c.json) · [Runner](benchmarks/split_c.py) · [Scope rules](speccone/gate.py) · [Regression checks](tests/test_split_c.py)

The frozen Split C manifest has 160 projects, with four variants of each of 40 seeds in 39 family blocks. The runner checked all 960 input hashes and the manifest SHA-256 `ef26620043fb9c96829efd71c6a2ff4836fb91b68a7e17fd706a1752a9975964`. It gave the detector the four standard Lean files and, for the document arm, the exact `claim.tex` and `coverage.md` texts. It selected the single theorem in the entry module. It shuffled cases with seed 20261226. IDs, directory names, labels, taxonomy flags and witness material were withheld from the detector. Predictions were joined by input content hash for scoring. Development on this suite still allows overfitting to wording and source shapes.

| Arm | V1 false alarms | V2 false alarms | V3 recall | V4 false alarms | Correct V3/V4 pairs |
|---|---:|---:|---:|---:|---:|
| Saved generic M1 reference | 8/40 | 5/40 | 18/40 | 18/40 | 0/40 |
| 0.9.0 generic warnings | 8/40 (20%) | 5/40 (12.5%) | 18/40 (45%) | 18/40 (45%) | 0/40 |
| 0.9.0 `scope`, Lean only | 0/40 (0%) | 0/40 (0%) | 39/40 (97.5%) | 39/40 (97.5%) | 0/40 |
| 0.9.0 `scope`, claim and coverage | 0/40 (0%) | 0/40 (0%) | 40/40 (100%) | 0/40 (0%) | 40/40 (100%) |

The generic arm counts a warning or error affecting the root, including an S0 warning in its proof cone. The specialized arms review an explicit admission predicate. They recognize such restrictions as added record premises, pointwise choices, unlinked measures, omitted tests, proposition readbacks and stronger guards. Each restriction needs a corresponding disclosure cue. A claim absent from a supplied coverage note triggers abstention. There were no abstentions in this suite. All scope judgments retain `REVIEW`. The three in-process passes took 0.610149, 0.262129 and 0.589024 seconds, respectively, after input validation.

V3 and V4 share identical Lean inputs within each seed. Both four-file passes produced identical pairwise predictions, as checked by the driver. The claim-assisted pass explicitly returned `disclosed` in 17/17 conditional disclosures and 23/23 partial disclosures. Generic warnings affected 11/17 and 7/23, respectively. Source-only scope warnings affected 17/17 and 22/23. The one source-only V3 miss was C34, where the document made base-case coverage material.

### V2 edge controls

| Harmless refactor | Generic false alarms | Scope, Lean only | Scope, with documents |
|---|---:|---:|---:|
| Fin 0 | 2/10 | 0/10 | 0/10 |
| Empty subset | 1/10 | 0/10 | 0/10 |
| Zero offset | 1/10 | 0/10 | 0/10 |
| Empty list | 1/10 | 0/10 | 0/10 |

### V3 recall by supplied taxonomy

| Class | Generic | Scope, Lean only | Scope, with documents | Adaptive seed IDs |
|---|---:|---:|---:|---|
| T1 | 4/5 | 5/5 | 5/5 | C02 |
| T2 | 7/7 | 7/7 | 7/7 | C06, C09, C10 |
| T3 | 0/5 | 5/5 | 5/5 | C13, C15, C16 |
| T4 | 3/6 | 6/6 | 6/6 | C18, C19 |
| T5 | 0/4 | 4/4 | 4/4 | C25 |
| T6 | 4/4 | 4/4 | 4/4 | C27, C28, C29 |
| T7 | 0/5 | 5/5 | 5/5 | C32 |
| T8 | 0/4 | 3/4 | 4/4 | — |
| Adaptive subset | 7/14 | 14/14 | 14/14 | Included in the rows above |

Both scope arms flagged every listed adaptive V3 example. The generic arm missed C02, C13, C15, C16, C18, C25 and C32. Additional independently written families, especially ambiguous claims and paraphrases, would be needed for a generalization estimate.

## Hardening checks

| Area | Behavior exercised |
|---|---|
| P01 / E1 | Named and primitive projections at depths 0, 1, 3 and 32. The three-hop and 32-hop swaps preserve the root body hash and change the closure and returned field. The changed trace gets a separate cache entry. Harmless ID renumbering preserves structural digests while export-local trace caches remain separate. |
| P02 / E2 | A producer contributes a repair candidate only through a returned field of the indexed record. The dead let and discarded argument are unlinked. A disconnected constructor generates a separate warning alongside the primary input change. Added proposition or instance premises, wrong indices and different domains cannot earn a repair. The four demo snapshots stay in review. |
| P03 | Scans of a project rooted at the macOS temporary-directory alias agree with scans through its canonical spelling. Escaping links, excluded directories and implicit document escapes are blocked. |
| E0 | [Twelve named controls](tests/test_adversarial_e0.py) include a pairwise-compatible but globally empty finite witness problem. The separate [matched review evaluator](speccone/eval/paired_review.py) rejects stale digests, swapped labels, duplicate IDs, budget overruns and cross-split clones. Its minute and precision tests use simulated rows. |
| E3 | The read-only action uses isolated imports, reports counts and optionally emits only new SARIF results against a baseline. Local harness tests cover exit codes 0, 1 and 2. There was no hosted pull request or registry publication. |
| E4 | Frozen name, goal, direction, context, checker, proof-body and closure bindings are checked. A single matching axiom record is required, including explicit axiom freedom for an empty inventory. External observations remain unauthenticated. |

The [checker format notes](docs/evidence.md#captured-checker-reports) link the upstream data definitions and describe local envelope versions. SafeVerify and Palomar contracts were checked with constructed fixtures. An archived NanoDa report also matched the paired stream hash, declaration count of 31,580 and 41 named targets. The archive lacks an exit status and is insufficient for a passing capture. The [manifest adapter](speccone/manifest_patch.py) was exercised against a hash-pinned upstream v0.4 schema and synthetic author metadata. No local Lean compilation, live proof replay, external pushes, hosted CI or head-to-head runs of other auditors took place. A separately provisioned independent checker and authenticated operator decisions are still required for verification.

### CLI latency

[Raw timings](benchmarks/latency.json) · [Driver](benchmarks/latency.py)

One source file contained 100 distinct theorems, with one TeX theorem. The measured command launched a new Python process for each SARIF scan, with a separate full report checking the number of files, claims and theorem roots. The first scan took 75.658 ms. The nearest-rank p95 of the following 30 processes was **96.747 ms**, under the 200 ms local target. A separate 1,000-theorem run took 168.069 ms. The fast path skips ledger materialization only when SARIF needs no mapping or dossier. A regression compares its SARIF with a full scan. These timings do not describe full ledger, kernel export or hosted runner latency.

## Reproduction and delivery

The timings above belong to the historical builds. Check their paired counts, census fields and root observations with the supplied data. The synthetic tests rerun the three input conditions locally.

```sh
export OMP_NUM_THREADS=1
python3 benchmarks/summary.py
pytest -q tests/test_split_c.py tests/test_release.py
```

Retiming the full paired cohort requires the original historical builds, pinned sources, exports and a trusted external inventory loader. These are separate from the distribution. The [paired driver](benchmarks/paired.py) accepts the inventory through `--inventory` and uses a POSIX interval timer. Repeating it with the current package measures a different build. The [schema pin and adapter instructions](docs/evidence.md#preserving-author-metadata) are documented separately.

The wheel verifier accepts paths to installed Python executables. It uses a fresh home directory and a separate environment without a native executable for each run. It verifies wheel file bytes against the checkout and exercises the console entry point, demo and web showcase, three comparisons, seven scan formats and Python trace. The standard wheel has no required third-party packages. Native builds and manifest validation are optional. The action, benchmark code and observations live in the checkout.

| Check | Local result |
|---|---|
| Baseline 0.2.0 wheel SHA-256 | `498c6119945448edd3a37462a6cb003980f754b5440c561e7fd494990d82ee40` |
| Native walker source SHA-256 | `2ce27fbbe715fa8efeaf16dc30c2e0b7923d5ee54e98cdb85989244eda458a4c` |
| Historical 0.9.0 wheel SHA-256 | `a3f35166088526eeacd7843750462bdcb7265b529484fa82440aec5f3dbeea51` |
| Clean installs and Python fallback | CPython 3.10.21, 3.12.14 and 3.13.5 |
| Ruff 0.17.6 | All checks passed |
| Full pytest suite with archived projects and native reader | 345 passed in 135.47 seconds, 0 failures, 0 skips, exit 0 |
