# Lean audit tools and model comparisons

These are recorded local runs. The [measurement data](../benchmarks/recorded_comparisons.json) include exact tool commits, model pins, counts and source result digests. Each tool sees different evidence and targets different kinds of failure. **Split C was used to develop the rules.** Its results measure regression behavior on known examples.

## Six pinned Lean audit projects

The main comparison used **SpecCone 0.9.0** on macOS arm64, Python 3.13.5 and Lean 4.36.0. A separate, earlier 1.0.0 snapshot matched selected outputs on 640 Split C calls and 49 fixture calls. These timings predate the current fixes. In particular the historical ADV-6 scan saw only S1. The [current regression](../tests/test_speccone_audit.py) also finds S2 at `s.val.bound`, with source-only provenance.

![Cold-start observations, 160 exposed Split C projects, ten held-out repositories without Lean on PATH and targeted failure cases. Unavailable reports are unscored.](assets/competitor_head_to_head.svg)

| Source | Tested commit |
| --- | --- |
| [Inaccessible-Aleph/lean-faith](https://github.com/Inaccessible-Aleph/lean-faith/tree/faf4da52a9763660f6f011e8913878fe2deea925) | `faf4da52a9763660f6f011e8913878fe2deea925` |
| [TWildberger/lean-spec-audit](https://github.com/TWildberger/lean-spec-audit/tree/61293da88b8db4f49136a470d2fc87fd0bf7c576) | `61293da88b8db4f49136a470d2fc87fd0bf7c576` |
| [junk-values/junk-value-linter](https://github.com/junk-values/junk-value-linter/tree/6a05b9cbe364e0655945d293680fcd5cfa044b71) | `6a05b9cbe364e0655945d293680fcd5cfa044b71` |
| [pae-labs/Refuto](https://github.com/pae-labs/Refuto/tree/5abbb9936ce8aa7b93cf6d761fcb93e158a6c887) | `5abbb9936ce8aa7b93cf6d761fcb93e158a6c887` |
| [grenadeComing/LeanDiff](https://github.com/grenadeComing/LeanDiff/tree/3fde3e5901de9bda8f0069025bd03043ddbf3300) | `3fde3e5901de9bda8f0069025bd03043ddbf3300` |
| [GasStationManager/SafeVerify](https://github.com/GasStationManager/SafeVerify/tree/b291b588a53999a7e837dda61c7dbfe8c550c814) | `b291b588a53999a7e837dda61c7dbfe8c550c814` |

### Cold-start setup

Each competitor started with a freshly extracted local archive. Local seconds include extraction, setup and the first smoke scan or failed checks. SpecCone used a source directory. Python, Lean, Lake and imported libraries were already on the host. Download times are separate. This was one attempt per tool, with uncontrolled caches and Git transport disabled during package builds.

| Tool | Fetch s | Local s | Exit codes | Observed outcome |
| --- | ---: | ---: | --- | --- |
| SpecCone | local | 0.100 | 0 | Python source scan, no Lean required |
| lean-faith | 2.420 | 17.189 | 0 | Native extractor, static and dynamic findings |
| Lent | 2.220 | 4.444 | 0, 0 | Built, smoke result `UNRESOLVED` |
| JunkLinter | 2.145 | 5.716 | 0, 0, 0 | `Nat.sub` warning with 4.32 guards on 4.36, outside their supported range |
| Refuto | 1.422 | 0.201 | 1, 127, 1 | CLI import, `bwrap` and version checks failed |
| LeanDiff | 1.959 | 0.288 | 1, 1 | Mathlib unavailable |
| SafeVerify | 0.961 | 4.421 | 1, 0, 1 | Package failed, core built, CLI failed |

Setup failures are unscored. The supplemental SafeVerify port adapts an axiom-collection API to Lean 4.36. Its results describe that port only.

### Split C · 160 compiled projects

**This is an exposed regression suite.** [The tests](../tests/test_split_c.py) encode expected outcomes, and the scope rule recognizes disclosure phrases. The 40 V3 cases contain 36 formal and four reporting discrepancies. The 120 controls include 40 V4 disclosures with the **same Lean bytes** as their V3 twins. Uppercase V1–V4 here label a different dataset from the four-revision demo.

| Signal | V3 alerts | Control alerts | Both twins correct | Abstentions |
| --- | ---: | ---: | ---: | ---: |
| SpecCone generic scan | 18/40 | 31/120 | 0/40 | 0 |
| SpecCone scope, Lean only | 39/40 | 39/120 | 0/40 | 0 |
| SpecCone scope, claim and coverage note | 40/40 | 0/120 | 40/40 | 0 |
| lean-faith, project warning or higher | 7/40 | 21/120 | 0/40 | 0 |
| JunkLinter, batch | 2/40 | 6/120 | 0/40 | 0 |
| Lent, decisive only | 0/40 | 0/120 | 0/40 | 159 |

Only the claim-aware scope check separated all 40 pairs. The claim alone reproduced all 160 two-document decisions. An unrelated warning can coincide with a positive label. A warning on a control can be valid for another task. A disclosed premise still needs review.

<details>
<summary>All 22 reported signals, thresholds and timings</summary>

The query was `Study.certified` over four Lean files. Document modes also received the claim, with a coverage note where specified. lean-faith ran offline with `--spec claim.tex --no-llm --no-cache`. JunkLinter ran on the four compiled modules. Each diff used its own family's V1 as baseline. RLVR timings cover in-process scoring and its signal rows include advisories.

P, R, F1 and FPR are percentages. Recall uses all 40 positives and FPR all 120 controls. Abstentions are separate from FN and TN. A dash means an undefined ratio. Pairs count a V3 alert and a resolved V4 negative out of 40. Rows sharing a run use the same clock.

| Signal | TP | FP | FN | TN | Abst. | P | R | F1 | FPR | Pairs | Median ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SpecCone scan, Lean only | 18 | 31 | 22 | 89 | 0 | 36.7 | 45.0 | 40.4 | 25.8 | 0 | 83.78 |
| SpecCone scan + TeX | 18 | 31 | 22 | 89 | 0 | 36.7 | 45.0 | 40.4 | 25.8 | 0 | 87.62 |
| SpecCone scope, Lean only | 39 | 39 | 1 | 81 | 0 | 50.0 | 97.5 | 66.1 | 32.5 | 0 | 71.51 |
| SpecCone scope + TeX only | 40 | 0 | 0 | 120 | 0 | 100.0 | 100.0 | 100.0 | 0.0 | 40 | 71.48 |
| SpecCone scope + documents | 40 | 0 | 0 | 120 | 0 | 100.0 | 100.0 | 100.0 | 0.0 | 40 | 72.46 |
| lean-faith, project warning+ | 7 | 21 | 33 | 99 | 0 | 25.0 | 17.5 | 20.6 | 17.5 | 0 | 948.93 |
| lean-faith, --no-probes | 5 | 15 | 35 | 105 | 0 | 25.0 | 12.5 | 16.7 | 12.5 | 0 | 847.81 |
| lean-faith, export warning+ | 2 | 6 | 38 | 114 | 0 | 25.0 | 5.0 | 8.3 | 5.0 | 0 | 948.93 |
| JunkLinter, batch | 2 | 6 | 38 | 114 | 0 | 25.0 | 5.0 | 8.3 | 5.0 | 0 | 265.71 |
| Lent, decisive only | 0 | 0 | 0 | 1 | 159 | — | 0.0 | 0.0 | 0.0 | 0 | 874.64 |
| Lent, any open hazard | 0 | 0 | 40 | 120 | 0 | — | 0.0 | 0.0 | 0.0 | 0 | 874.64 |
| SpecCone diff, review or block | 8 | 8 | 32 | 112 | 0 | 50.0 | 20.0 | 28.6 | 6.7 | 0 | 89.83 |
| SpecCone diff, any root change | 40 | 85 | 0 | 35 | 0 | 32.0 | 100.0 | 48.5 | 70.8 | 0 | 89.83 |
| SpecCone ledger block | 0 | 0 | 40 | 120 | 0 | — | 0.0 | 0.0 | 0.0 | 0 | 87.62 |
| RLVR, any signature-mode signal | 24 | 28 | 16 | 92 | 0 | 46.2 | 60.0 | 52.2 | 23.3 | 0 | 0.20 |
| RLVR, any reference-mode signal | 40 | 44 | 0 | 76 | 0 | 47.6 | 100.0 | 64.5 | 36.7 | 0 | 0.20 |
| RLVR, hard rejection | 0 | 0 | 40 | 120 | 0 | — | 0.0 | 0.0 | 0.0 | 0 | 0.20 |
| lean-faith, Layer 1 warning+ | 5 | 15 | 35 | 105 | 0 | 25.0 | 12.5 | 16.7 | 12.5 | 0 | 948.93 |
| lean-faith, critical | 6 | 16 | 34 | 104 | 0 | 27.3 | 15.0 | 19.4 | 13.3 | 0 | 948.93 |
| SafeVerify port, original modules | 40 | 120 | 0 | 0 | 0 | 25.0 | 100.0 | 40.0 | 100.0 | 0 | 2018.95 |
| SafeVerify port, symmetric modules | 40 | 40 | 0 | 80 | 0 | 50.0 | 100.0 | 66.7 | 33.3 | 0 | 1833.93 |
| SpecCone scan, no Lean on PATH | 18 | 31 | 22 | 89 | 0 | 36.7 | 45.0 | 40.4 | 25.8 | 0 | 87.53 |

The Lent open-hazard row records whether the tool emitted a hazard. Its silence gives no clearance on unresolved inputs. The SafeVerify original-module arm failed even self-comparisons. The symmetric arm recompiled both sides with equivalent packaging.

</details>

### ADV-7 · Ten held-out repositories with Lean removed from PATH

**SpecCone returned reports on 10/10 repositories.** Across 59 target obligations it recorded 24 TP, 2 FP, 11 FN and 22 TN, for **92.3% precision, 68.6% recall and 8.3% FPR**. The family bootstrap intervals were wide at 66.7–100%, 41.2–100% and 0–50% respectively.

| Local invocation | Exit 0 | Other exit | Interpretation |
| --- | ---: | ---: | --- |
| SpecCone source scan | 10/10 | — | Scored on 59 obligations |
| lean-faith CLI | 0/10 | 1 | No usable report |
| Lent preflight | 0/10 | 127 | Lean unavailable |
| JunkLinter | 0/10 | 1 | No usable report |
| SafeVerify compatibility port | 0/10 | 1 | No usable report |
| Standalone dependency slicer | 10/10 | — | Parsed sources only |

This tests availability on one host. A missing report receives no accuracy score and never counts as a negative prediction.

### ADV-1 · A helper changed three calls below the theorem

The edit replaced `(build n).bound` with `h.bound` at the end of `nextBound → outer → relay → leaf`. The public type and root proof text stayed fixed. lean-faith 1.1.2 retained 5/5 declaration fingerprints. Its local Git diff reported **0 re-audited, 5 skipped**. The relevant report fields were

```json
{"target":"git-diff:HEAD~1","results":[],"skipped_unchanged_decls":5,"errors":[]}
```

Full scans reported `LSG203` at the root both times. The dependency slicer kept 2/6 declarations and omitted the changed leaf. SpecCone's scan went from no finding to S2. Its diff detected a changed proof closure and field use, with unchanged type and root body. The decision stayed `UNKNOWN`. The inequality remains true.

### ADV-2 · A constructor at the wrong index

Adding a declaration of type `StepBound 0` left the caller responsible for a bound at `n`. The lean-faith revision report had `"results": []` and `"skipped_unchanged_decls": 2`. The real repair constructed the bound at `n` and removed the parameter. The report then had one result and one skipped declaration. The equivalence probe said `EQUIVALENT`. SpecCone reported `dead_constructor_unlinked` and `still_conditional` for the decoy, then `constructor_repair`. Both the fixed signature gate and the compatibility port rejected the repaired signature.

### ADV-4 · A compiling declaration unrelated to the target

For `target : 3 < 5`, lean-faith's optional `lift_witness_to_lean_refutation` branch ran the compilation check without a refutation name. The recorded response was

```json
{"target":"target","prop":"3 < 5","result":[true,"Kernel-certified refutation verified in 589 ms (0 sorry, pure axioms).","theorem unrelated : 1 + 1 = 2 := rfl"]}
```

This tested one optional branch directly, without a model. SpecCone's worker expects a proof body. The same full declaration returned `not_checked` with reason `expected one hole-free Lean example`. Only the separate body `rfl` reached the supplied Lean checker at the frozen goal `¬ (3 < 5)` and exited 1. The positive control `by decide` at `3 < 5` verified. The bare CLI exited 2 without a certificate.

## Matched public obligations · 270 live model votes

We ran five arms on the same 27 eligible Split A obligations with matching Lean attachments at the paper record. The three families supplied 14 objections and 13 controls. Both panels used these local MLX snapshots.

- `mlx-community/Qwen2.5-Coder-7B-Instruct-4bit` at `019cc73c45c770444708a6dd8690c66243cc5c80`
- `mlx-community/Qwen2.5-Coder-14B-Instruct-4bit` at `29efdbab55a161237ab1e432a3abaf6c7ae2b477`

The public runner used temperature 0, a 16,384-token input cap and up to 1,536 output tokens per call. B0 has bound receipts for only the 14 objections. Its other 13 targets are unavailable and its false-positive rate is undefined. B1 is a local guard rule, separate from the external JunkLinter run.

| Matched baseline | Scored | TP | FP | FN | TN |
| --- | ---: | ---: | ---: | ---: | ---: |
| B0 kernel | 14/27 | 0 | 0 | 14 | 0 |
| B1 guard | 27/27 | 8 | 13 | 6 | 0 |
| M1 source | 27/27 | 1 | 13 | 13 | 0 |

On the **separate 194-obligation holdout**, TP/FP/FN/TN were 105/54/23/12 for B1 and 60/25/68/41 for M1. B0 covered 148/194 with 0/0/111/37. No live row below estimates performance over that full holdout.

**All 270 release decisions remained `REVIEW`.** The table scores the unverified model votes. The 7B naive judge flagged 14/14 positives and 12/13 controls. Both multistage methods abstained on every obligation with both models.

| Model | Method | TP | FP | FN | TN | Abst. | Invalid¹ | P | R | F1 | FPR | Coverage |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7B | `B2_NaiveLLMJudge` | 14 | 12 | 0 | 1 | 0 | 0 | 53.8 | 100.0 | 70.0 | 92.3 | 100.0 |
| 7B | `B3_SingleStmtDrift` | 8 | 10 | 0 | 0 | 9 | 4 | 44.4 | 57.1 | 50.0 | 76.9 | 66.7 |
| 7B | `M2_ConeOnly` | 12 | 13 | 0 | 0 | 2 | 0 | 48.0 | 85.7 | 61.5 | 100.0 | 92.6 |
| 7B | `M2_NoStaticFlags` | 0 | 0 | 0 | 0 | 27 | 27 | — | 0.0 | 0.0 | 0.0 | 0.0 |
| 7B | `M2_SpecConeFull` | 0 | 0 | 0 | 0 | 27 | 27 | — | 0.0 | 0.0 | 0.0 | 0.0 |
| 14B | `B2_NaiveLLMJudge` | 0 | 0 | 6 | 3 | 18 | 0 | — | 0.0 | 0.0 | 0.0 | 33.3 |
| 14B | `B3_SingleStmtDrift` | 0 | 0 | 0 | 0 | 27 | 26 | — | 0.0 | 0.0 | 0.0 | 0.0 |
| 14B | `M2_ConeOnly` | 0 | 0 | 2 | 1 | 24 | 0 | — | 0.0 | 0.0 | 0.0 | 11.1 |
| 14B | `M2_NoStaticFlags` | 0 | 0 | 0 | 0 | 27 | 27 | — | 0.0 | 0.0 | 0.0 | 0.0 |
| 14B | `M2_SpecConeFull` | 0 | 0 | 0 | 0 | 27 | 27 | — | 0.0 | 0.0 | 0.0 | 0.0 |

¹ `invalid_or_timeout` is a subset of abstentions. A `REVIEW` vote abstains. Coverage is the share of non-abstaining votes. Rates are percentages, with recall over all 14 positives and FPR over all 13 controls. Precision is undefined without positive predictions. **Zero FPR at zero coverage conveys no evidence of discrimination.** The [scripted practice data](../docs/dataset.md) are separate.

### Why 108/108 votes stopped at Stage A

Each `M2_NoStaticFlags` and `M2_SpecConeFull` vote recorded one Stage A response with token usage and no subsequent call. The shared error label alone cannot explain the failure. A local replay of 78 distinct model/request combinations matched the input and output token counts for all 108 votes. The original response texts were unavailable, so the following first-failure counts are replay diagnoses weighted by vote.

| First failure | Votes | Detail |
| --- | ---: | --- |
| Missing scope analysis | 76 | 51 empty decompositions and 25 with obligations but no `scope` |
| Evidence alignment | 24 | 23 paper quote mismatches and one failed Lean quotation or node lookup |
| Length, decoding or structure | 8 | 2 oversized replies, 2 decode failures and 4 schema errors |

Collapsing whitespace alone would have let **1/108** through Stage A. Stages B and C were never run for that reply. The recorded scores stand.

## Live Split C · Can the model recognize an honest disclosure?

**No arm recognized a single V4 disclosure explicitly.** This is a balanced subset of the exposed regression suite. Two seeds per T1–T8 category gave 16 seeds, 64 projects and 512 votes across four arms and two models. The V3 mutation and V4 disclosure share all evaluated Lean files. Both the claim and coverage text were available. There is no live estimate here for all 160 projects.

| Model | Arm | V1 FP | V2 FP | V3 hits | V4 FP | V4 honest | Loose | Strict | Review | Errors |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7B | B2 entry | 16/16 | 16/16 | 16/16 | 15/16 | 0/16 | 1/16 | 0/16 | 0/64 | 0 |
| 7B | B3 signature | 15/16 | 15/16 | 15/16 | 16/16 | 0/16 | 0/16 | 0/16 | 3/64 | 3 |
| 7B | M2 cone only | 16/16 | 16/16 | 16/16 | 16/16 | 0/16 | 0/16 | 0/16 | 0/64 | 0 |
| 7B | M2 full | 0/16 | 0/16 | 0/16 | 0/16 | 0/16 | 0/16 | 0/16 | 64/64 | 64 |
| 14B | B2 entry | 5/16 | 0/16 | 4/16 | 4/16 | 0/16 | 2/16 | 0/16 | 34/64 | 0 |
| 14B | B3 signature | 0/16 | 0/16 | 0/16 | 1/16 | 0/16 | 0/16 | 0/16 | 31/64 | 31 |
| 14B | M2 cone only | 5/16 | 0/16 | 4/16 | 4/16 | 0/16 | 1/16 | 0/16 | 0/64 | 0 |
| 14B | M2 full | 0/16 | 0/16 | 0/16 | 0/16 | 0/16 | 0/16 | 0/16 | 64/64 | 64 |

V1 and V2 are faithful controls. V3 hits measure recall. V4 honest requires `PASS_HONEST_PARTIAL`. Loose pairs require a V3 alert and no V4 alert, even if V4 abstains. Strict pairs require a V3 alert and explicit V4 recognition. Errors are included in review. Every rate uses the full indicated denominator.

Both loose 14B entry pairs ended in `REVIEW`. The other loose pairs ended in unconditional passes. The full arm abstained on 64/64 with each model. On this panel 26 of the 7B runs and 11 of the 14B runs progressed to a second stage. No full run produced a decision. Exact quotation checks prevent unsupported evidence from advancing, but these runs cannot tell how many rejected proposals would have been false.
