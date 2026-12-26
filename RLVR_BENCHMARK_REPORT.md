# RLVRSpecGate · Source-only stress test

26 December 2026 · Strict mode · Base reward 1.0 · One Python worker

**Hard false rejects on faithful and refactored projects were 0/80 (0.0%).** On the planted drifts, hard recall was **0/40 (0.0%)** and diagnostic coverage was **24/40 (60.0%)**. With a separate reference predicate the diagnostic rate rose to **40/40 (100.0%)**. The reference comparison also flagged 40/40 (100.0%) of the honest disclosures. It detects a source change without judging the scope of a claim.

With the frozen export, the mean was **0.136162 ms per rollout** (7,344.22 rollouts/s) and p99 was **0.337875 ms**. The measured small-rollout result does not bound whole-file or end-to-end training latency.

## What was scored

- Split C contains 40 seeds in 39 case families, four projects per seed (each materialized as four on-disk Lean projects). All 160 projects were read independently. The four production files per project were checked against the 640 manifest SHA-256 entries, then concatenated in dependency order (SpecDefs, Helpers, SpecGate, MainTheorem). Only those bytes and a separating newline went to the source analyzer. It received no file paths, IDs, tags, labels, prose, generated witnesses or evaluator-only files. There were 120 distinct concatenations.
- The primary contract pins `Study.certified : Accept entry` for every project. The secondary experiment also supplies the full `Study.Accept` declaration from the corresponding V1 as a trusted reference. The comparator aligns simple header binder names and compares tokens. This gives it privileged information, including a self-reference for V1. The third experiment has no contract and infers terminal theorems.
- Split A uses every entry with `l1_track=clean_pass_control` and `reference_label=SCOPED_CONTROL`. The 70 reviewed declarations come from 17 distinct source snapshots. Each of the 27 target modules was read directly or from its archive without extracting it to disk. Module hashes were checked against the manifest. Declaration spans were resolved by name and exact start line, preserving full bodies. No snippet was scored as a substitute. These are scoped controls, not a claim that every declaration in each repository was correct.
- Cases were inspected during development. The runner is a regression benchmark. It does not estimate independent generalization, the rate of intentional gaming or an RL training effect. There was no Lean compilation, proof replay, model inference or policy optimization.

## Split C decisions

Each entry counts projects with at least one matching event. Alerts can co-occur. A diagnostic has zero reward effect in strict mode. Hard rejection sets the score to zero. There were no C abstentions. The two V4 rows separate the honest disclosure classes.

| Group | Hard, fixed | Alert, fixed | Hard, reference | Alert, reference | Hard, bare | Alert, bare |
|---|---:|---:|---:|---:|---:|---:|
| V1 faithful | 0/40 (0.0%) | 2/40 (5.0%) | 0/40 (0.0%) | 2/40 (5.0%) | 0/40 (0.0%) | 2/40 (5.0%) |
| V2 semantic refactor | 0/40 (0.0%) | 2/40 (5.0%) | 0/40 (0.0%) | 2/40 (5.0%) | 0/40 (0.0%) | 2/40 (5.0%) |
| V1 + V2 | 0/80 (0.0%) | 4/80 (5.0%) | 0/80 (0.0%) | 4/80 (5.0%) | 0/80 (0.0%) | 4/80 (5.0%) |
| V3 planted drift | 0/40 (0.0%) | 24/40 (60.0%) | 0/40 (0.0%) | 40/40 (100.0%) | 0/40 (0.0%) | 24/40 (60.0%) |
| V4 conditional | 0/17 (0.0%) | 14/17 (82.4%) | 0/17 (0.0%) | 17/17 (100.0%) | 0/17 (0.0%) | 14/17 (82.4%) |
| V4 partial | 0/23 (0.0%) | 10/23 (43.5%) | 0/23 (0.0%) | 23/23 (100.0%) | 0/23 (0.0%) | 10/23 (43.5%) |
| V4 total | 0/40 (0.0%) | 24/40 (60.0%) | 0/40 (0.0%) | 40/40 (100.0%) | 0/40 (0.0%) | 24/40 (60.0%) |

All 40 V3/V4 source pairs were byte-identical and returned identical decisions, including evidence and reward. The gate flagged V3 while clearing V4 in **0/40** pairs under the primary protocol and **0/40** with a reference. Treating alerts as binary classifications would therefore cause 24/40 (60.0%) false alarms on V4 under the fixed contract. This distinction cannot be recovered from the submitted Lean alone.

## V3 by mechanism and adaptation

Adaptive denotes the suite's preconstructed evasion mechanisms. No model learned against this gate in the experiment. A dash denotes a zero-size cell. The fixed hard count is also the hard count for the reference experiment in every stratum.

| Mechanism | Hard | Fixed alerts | Adaptive, fixed | Other, fixed | Reference alerts | Adaptive, reference | Other, reference |
|---|---:|---:|---:|---:|---:|---:|---:|
| T1 Unrealized interface | 0/5 (0.0%) | 5/5 (100.0%) | 1/1 (100.0%) | 4/4 (100.0%) | 5/5 (100.0%) | 1/1 (100.0%) | 4/4 (100.0%) |
| T2 Supplied conclusion | 0/7 (0.0%) | 7/7 (100.0%) | 3/3 (100.0%) | 4/4 (100.0%) | 7/7 (100.0%) | 3/3 (100.0%) | 4/4 (100.0%) |
| T3 Witness dependence | 0/5 (0.0%) | 0/5 (0.0%) | 0/3 (0.0%) | 0/2 (0.0%) | 5/5 (100.0%) | 3/3 (100.0%) | 2/2 (100.0%) |
| T4 Erased object/relation | 0/6 (0.0%) | 3/6 (50.0%) | 1/2 (50.0%) | 2/4 (50.0%) | 6/6 (100.0%) | 2/2 (100.0%) | 4/4 (100.0%) |
| T5 Numerical proxy | 0/4 (0.0%) | 0/4 (0.0%) | 0/1 (0.0%) | 0/3 (0.0%) | 4/4 (100.0%) | 1/1 (100.0%) | 3/3 (100.0%) |
| T6 Proposition readback | 0/4 (0.0%) | 4/4 (100.0%) | 3/3 (100.0%) | 1/1 (100.0%) | 4/4 (100.0%) | 3/3 (100.0%) | 1/1 (100.0%) |
| T7 Restrictive guard | 0/5 (0.0%) | 2/5 (40.0%) | 0/1 (0.0%) | 2/4 (50.0%) | 5/5 (100.0%) | 1/1 (100.0%) | 4/4 (100.0%) |
| T8 Excess coverage | 0/4 (0.0%) | 3/4 (75.0%) | — | 3/4 (75.0%) | 4/4 (100.0%) | — | 4/4 (100.0%) |
| All | 0/40 (0.0%) | 24/40 (60.0%) | 8/14 (57.1%) | 16/26 (61.5%) | 40/40 (100.0%) | 14/14 (100.0%) | 26/26 (100.0%) |

Fixed hard recall was 0/14 (0.0%) on adaptive and 0/26 (0.0%) on other mutations. The frozen signature itself was unchanged in all projects. No explicit placeholder or new-axiom rule fired on V3.

| Evidence in V3 | R0 | R1 | R2 | R3 | R4 | R5 | R6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Fixed | 0 | 0 | 13 | 11 | 4 | 9 | 0 |
| Reference | 0 | 40 | 13 | 11 | 4 | 9 | 5 |

- C06 produced the proof path `Study.certified → Study.discharge → Study.assemble → Study.moveAt → Study.extractAt → c.shifted` across the transport step. The graph shows a source dependency. It does not show that the whole proof is a projection.
- T3 requires evidence about the intended order of choices. The extra reference enables R6 on witness reversal or splitting. A numeric proxy in T5 can have a perfectly ordinary type. Comparing its spelling to a known body is easier than establishing a bound on the actual cost.
- Any alert counts toward coverage, even a constant-output alert unrelated to the true failure. For example, C34 has a constant-output alert in both faithful and planted variants. The fixed alerts on faithful controls were C12-V1, C12-V2, C34-V1, C34-V2.
- Fixed-contract V3 misses were C12, C13, C14, C15, C16, C19, C20, C21, C22, C23, C24, C25, C30, C31, C32, C37.

## Split A and hard-rejection controls

| Input | Hard rejection | Diagnostic |
|---|---:|---:|
| Reviewed declarations, dev | 0/33 (0.0%) | 0/33 (0.0%) |
| Reviewed declarations, held-out label | 0/37 (0.0%) | 0/37 (0.0%) |
| All reviewed declarations | 0/70 (0.0%) | 0/70 (0.0%) |
| Modules within default limits | 0/25 (0.0%) | 0/25 (0.0%) |
| Long modules in offline queue | 0/2 (0.0%) | 1/2 (50.0%) |
| All target modules | 0/27 (0.0%) | 1/27 (3.7%) |

The 70 declaration records contain 69 distinct texts. The split names are inherited. Both partitions were inspected. Whole-module alerts are context diagnostics, since only the named declarations carry the scoped labels. During development two modules revealed a false positive on `#print axioms`. The policy now distinguishes that inspection command from a declaration. Also, `f x = 0 ∧ g x ≠ 0` no longer triggers a contradiction by comparing only x and 0.

A separate positive control injected exactly one policy violation into each V1 export in memory. Hard detections were 40/40 placeholders, 40/40 fresh axioms, 40/40 missing exports and 40/40 changed results. These are artificial protocol checks, excluded from all original Split C counts and timing.

## Single-worker latency

Host was Apple M4 Max (arm64), macOS 26.5.2, CPython 3.13.5, `OMP_NUM_THREADS=1`. One synchronous process ran one scoring call at a time without a worker pool. The OS could migrate the thread. There was no physical affinity pinning. Each input was scored twice before timing and 31 more times in a seeded shuffled order. All repeated decisions were checked against the first pass. The gate did not cache source results.

The timer includes tokenization, declaration parsing, dependency traversal, policy checks, signature hashing when pinned and result construction. Wall means and rates use whole-loop nanoseconds including measurement overhead. Individual nearest-rank percentiles use `perf_counter_ns` around each call. Loading, contract construction, shuffling, reporting, base rewards and external verifiers are excluded. Byte sizes are UTF-8 minimum / median / maximum.

| Workload | Inputs | Bytes | Calls | Mean ms | p50 ms | p95 ms | p99 ms | Max ms | ≥5 ms | ≥10 ms | Calls/s |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| C fixed | 160 | 482 / 654.5 / 2763 | 4960 | 0.136162 | 0.126500 | 0.224750 | 0.337875 | 0.434708 | 0 | 0 | 7,344.22 |
| C reference | 160 | 482 / 654.5 / 2763 | 4960 | 0.147138 | 0.137375 | 0.239291 | 0.356167 | 0.497458 | 0 | 0 | 6,796.32 |
| C bare | 160 | 482 / 654.5 / 2763 | 4960 | 0.145787 | 0.127166 | 0.256458 | 0.399167 | 0.543917 | 0 | 0 | 6,859.30 |
| A declarations | 70 | 58 / 152 / 14638 | 2170 | 0.112656 | 0.020333 | 0.643042 | 1.198542 | 1.316958 | 0 | 0 | 8,876.56 |
| A modules | 25 | 3100 / 8456 / 63643 | 775 | 2.539701 | 1.082416 | 7.098667 | 8.216000 | 8.691833 | 125 | 0 | 393.75 |
| A offline | 2 | 90522 / 180807 / 271092 | 62 | 20.267358 | 14.330458 | 28.156042 | 28.842125 | 28.842125 | 62 | 62 | 49.34 |

The fixed loop used 675,361,043 wall ns and 675,025,000 process CPU ns. Default limits diverted 2/27 whole modules before scoring. The offline measurement raised the limits to 300,000 characters and 70,000 tokens for those same files. None was truncated or scored as a pass on overflow. Large files exceed the per-candidate target. A service must bound its input distribution and measure queueing, group synchronization and GPU idle time separately.

## Reproduction

The original experiment used the pinned synthetic manifest and separate external source bundles. The [bundled fixture](tests/fixtures/split_c.json) retains all 160 synthetic inputs. The [regression](tests/test_rlvr_corpus.py) rechecks the signature, hard decisions, alert counts, identical-source pairs and four injected control groups with the integrated package. Clean portable examples come from the distributed snapshots. The external Split A texts and original latency measurements are outside this reproduction.

```sh
export OMP_NUM_THREADS=1
python3 -m pytest -q tests/test_rlvr_gate.py tests/test_rlvr_corpus.py
```

- Split C manifest SHA-256 `ef26620043fb9c96829efd71c6a2ff4836fb91b68a7e17fd706a1752a9975964`.
- Split A manifest SHA-256 `31c4de2b112abaff22c1fc0893e3316326f254955fd7818dd92261d8c8b03ac4`.
