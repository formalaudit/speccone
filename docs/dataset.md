# PaperSpecDrift-Bench · practice data card

The public practice panel uses two tiny synthetic projects in [the manifest](../tests/fixtures/manifest.json) with separate labels and scripted responses. Its miniature kernel metadata is simulated. The six systems are kernel receipt lookup, a source guard heuristic, full-entry model judgment, single-statement model judgment, SpecCone static rules, and the three-stage model proposal engine. The guard heuristic is a local baseline. It is not a run of the upstream Junk-Value Linter.

The harness reports prediction metrics, never independently reviewed verdicts. Use `decision_coverage`, `false_block` on all clean obligations, `selective_false_block` on decided clean obligations, and `recall` on all material obligations. A review consumes a row and cannot earn a detection. Top-level accuracy counts only correct decisions over all obligations. Legacy binary alarm tables count a review as no positive alarm. For certificate yield use verified relevant receipts divided by proposals. Model costs require supplied prices and usage. Confidence intervals resample full families. The `selective_curve` utility compares thresholds when confidence scores are available.

For a new evaluation, freeze paper family, code ancestry, transformation template, problem, selected claims and reviewer decisions before inference. Use `eval.freeze.freeze` to reject split leakage, repeated root defects, missing permissions and unresolved labels. The optional `--freeze` manifest must match the panel exactly. Provide the same model access, reference, token budget and replay eligibility to competing systems. Report abstentions and failed jobs. The [local comparisons](comparisons.md) use different inputs and tasks. A controlled independent comparison with matched budgets and evidence remains open.

The annotated witness gallery consists of historical regression examples and one control. Their scripted responses are calibration material and must not enter blind tests. Original project texts and excerpts retain their respective rights. The MIT license covers SpecCone code and original synthetic fixtures. Check rights and permission for historical excerpts before redistribution. No original project archive or kernel export is bundled. Refer to [contributing](../CONTRIBUTING.md) for corrections.

## Reproduction

The portable suite skips external cases. To exercise the full opt-in suite, set `LEAN_BUNDLE_ROOT` to a local collection with a subdirectory for each short name in [the source inventory](../tests/public_bundles.py) and a separate `transport/` control. Only public Lean sources, selected disclosure files, TeX, build metadata and existing NDJSON exports are needed. Run `OMP_NUM_THREADS=1 pytest -q`. No Lean compilation is part of the tests.

| Component | Exercised locally |
|---|---|
| Python | 3.13 source and editable install, 3.10, 3.12 and 3.13 clean wheel installs |
| Lean source | 18 source inventory snapshots plus one transport control, including tar archives |
| lean4export | 3.1.0 NDJSON, gzip exports produced with Lean 4.35.0 |
| Workflow | Local read-only scan step and SARIF validation |
| Recorded external runs | [Aggregate data](../benchmarks/recorded_comparisons.json) for local tool comparisons and separate live panels of 27 public obligations and 64 controlled projects. The latter uses 16 seeds from the exposed regression suite. Raw sources and model replies are excluded. |
| Independent kernel replay and hosted CI | Outside the local release checks |

## Revision pairs and Split C

```sh
speccone eval pairs manifest.json --split holdout --labels labels.json \
  --predictions predictions.json --budget budget.json
```

A `speccone.pairs/1` panel freezes the input rows plus the canonical label and budget hashes. Protect this manifest before inference. Each observation binds its pair ID and the canonical digest of the complete input row, including both source hashes, family, lineage, clause, direction, allowed inputs, provenance, policy, availability and authorization. The [worked fixture](../tests/test_revision_controls.py) shows the complete schema and hand-checkable arithmetic. Score real, semi-synthetic and synthetic panels separately. Abstentions consume review time and count against recall. False repair rate uses all non-repair examples as the denominator. Macro F1 averages the classes occurring in truth or predictions. Undefined ratios include a reason.

The [Split C runner](../benchmarks/split_c.py) checks the frozen manifest, file digests and exact six-file allowlist, randomizes input order and joins predictions back to labels by input digest. Both Lean-only arms withhold the two documents. The optional gate rules were developed on this suite. Their scores measure regression behavior. They give no independent estimate of accuracy. See the [paired timings and full breakdown](../HARDENING_V09_BENCHMARK_REPORT.md).

## Bundled release fixtures

| Panel | Contents | How to check |
| --- | --- | --- |
| [Four revisions](../speccone/snapshots/) | One open input, a returned constructor, a disclosure and an unused constructor | `speccone demo --json` checks the four pinned file sets. All rows stay in review. |
| [Split C](../tests/fixtures/split_c.json) | 160 synthetic projects, four variants of each of 40 seeds in 39 family blocks | [The portable tests](../tests/test_release.py) replay three input conditions and compare all 480 predictions with the recorded rows. |
| [Rollout inputs](../tests/test_rlvr_corpus.py) | The four production Lean modules of each project, in dependency order | The 160 concatenations contain 120 distinct texts. Tests compare fixed and reference contracts, including 40 pairs with identical Lean. |
| [Software contracts](../tests/fixtures/software_bridge/) | Four designs, three languages, two variants, 24 files | The [independent expectations](../tests/test_software_bridge.py) specify rule, declaration, line, column and quoted text. Cases are rerun under neutral names. |
| [Web inputs](../tests/fixtures/anchored_interval/) | Four source directories with claims, notes and synthetic witnesses | The web regression exercises project upload and revision comparison. The scope detector receives only the allowlisted files in the separate six-file panel. |

The packed Split C fixture preserves the six evaluation files and the labels needed for scoring. The runner checks the packed SHA-256. Labels stay outside prediction inputs. To rerun on an original six-file collection, set `SPECCONE_SPLIT_C_ROOT` to the directory containing the pinned manifest and its project tree. The loader then validates the original manifest and all 960 file hashes. The saved [census](../benchmarks/census.json) contains the 16 comparison fields for each of 23 paired exports. Run `python3 benchmarks/summary.py` to check the archived counts and root-level equality without downloading exports.

For the full local suite install `.[test,space]` with Python 3.13, build the optional reader and provide the opt-in public project collection described above. The package and the self-contained Space do not depend on that collection. The [rollout report](../RLVR_BENCHMARK_REPORT.md) distinguishes its original 70 external declaration controls from the portable tests. The [software report](../SOFTWARE_BRIDGE_BENCHMARK.md) lists all twelve seeded edits. The [OASIS SARIF schema](../tests/schema/sarif-schema-2.1.0.json) is distributed with its [upstream terms](../tests/schema/LICENSE.md).
