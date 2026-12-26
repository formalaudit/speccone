# Software specification audit across Lean 4, Dafny and Verus

26 December 2026 · Source-only regression benchmark

**All 12 drifted files produced exactly one finding at the expected location. None of the 12 faithful files produced a finding.** The scan inspected 64 declarations in 24 files with no reported parsing gaps. The 151 Python tests passed with exit code 0, including validation against the complete SARIF 2.1.0 schema. No Lean, Dafny or Verus compiler or verifier ran.

[Source contracts](tests/fixtures/software_bridge/) · [Usage and interpretation](docs/software-bridge.md)

## What the result means

| Language | Faithful files flagged | Drifted files found | Exact locations | Trust blocks |
|---|---:|---:|---:|---:|
| Lean 4 | 0/4 | 4/4 | 4/4 | 0 |
| Dafny | 0/4 | 4/4 | 4/4 | 1 |
| Verus | 0/4 | 4/4 | 4/4 | 2 |
| **Total** | **0/12** | **12/12** | **12/12** | **3** |

The observed file-level false-positive rate is **0%** on these authored controls. The cases share four designs and informed the rules. They are small regression examples with industrial themes. Their labels record intended source contracts. Parse acceptance, type correctness, proof success, runtime behavior and external validity remain unmeasured. A silent scan cannot justify a verified reward or a release.

The main run used **no baseline**. The [test oracle](tests/test_software_bridge.py) specifies a rule, declaration, line, column and exact fragment for every drifted target. It also rescans under neutral filenames, verifies all byte slices against the raw UTF-8 files and joins results to the combined ledger. A missing guarantee has no text to underline. Its location is the surviving weak postcondition or, when absent, the declaration name. Contradictions point to the conflicting atom and carry the earlier premise as a related location.

## The 12 pairs

Positions use one-based lines and Unicode code-point columns. Byte intervals are zero-based and exclude the end. Each row links both source files.

| Domain | Language and files | Target | Rule | Line, column | UTF-8 bytes | Evidence |
|---|---|---|---|---:|---:|---|
| Sorting | Lean [faithful](tests/fixtures/software_bridge/sorting/faithful/Sort.lean) / [drifted](tests/fixtures/software_bridge/sorting/drifted/Sort.lean) | `stableSort_spec` | LEAN-T3 | 10, 5 | [198, 228) | Pairwise order only |
| Sorting | Dafny [faithful](tests/fixtures/software_bridge/sorting/faithful/Sort.dfy) / [drifted](tests/fixtures/software_bridge/sorting/drifted/Sort.dfy) | `StableSort` | DFY-T3 | 10, 11 | [217, 226) | `Sorted(r)` |
| Sorting | Verus [faithful](tests/fixtures/software_bridge/sorting/faithful/sort.rs) / [drifted](tests/fixtures/software_bridge/sorting/drifted/sort.rs) | `stable_sort` | VRS-T3 | 13, 13 | [257, 268) | `ordered(r@)` |
| Key check | Lean [faithful](tests/fixtures/software_bridge/auth/faithful/Check.lean) / [drifted](tests/fixtures/software_bridge/auth/drifted/Check.lean) | `checkKey_sound` | LEAN-T1 | 6, 33 | [154, 176) | `presented ≠ expected` contradicts equality |
| Key check | Dafny [faithful](tests/fixtures/software_bridge/auth/faithful/Check.dfy) / [drifted](tests/fixtures/software_bridge/auth/drifted/Check.dfy) | `CheckKey` | DFY-T1 | 3, 12 | [102, 116) | `0 <= presented` contradicts the preceding strict upper bound |
| Key check | Verus [faithful](tests/fixtures/software_bridge/auth/faithful/check.rs) / [drifted](tests/fixtures/software_bridge/auth/drifted/check.rs) | `check_key` | VRS-T1 | 7, 9 | [147, 168) | `expected != presented` reverses the operands |
| Agreement | Lean [faithful](tests/fixtures/software_bridge/consensus/faithful/Step.lean) / [drifted](tests/fixtures/software_bridge/consensus/drifted/Step.lean) | `step_safe` | LEAN-T2 | 21, 36 | [454, 465) | `t.preserved` projects the conclusion stored on line 18 |
| Agreement | Dafny [faithful](tests/fixtures/software_bridge/consensus/faithful/Step.dfy) / [drifted](tests/fixtures/software_bridge/consensus/drifted/Step.dfy) | `Step` | DFY-T0 | 12, 8 | [183, 191) | `{:axiom}` replaces the step proof |
| Agreement | Verus [faithful](tests/fixtures/software_bridge/consensus/faithful/step.rs) / [drifted](tests/fixtures/software_bridge/consensus/drifted/step.rs) | `step` | VRS-T0 | 20, 9 | [396, 402) | `assume` supplies agreement |
| Transfer | Lean [faithful](tests/fixtures/software_bridge/ledger/faithful/Transfer.lean) / [drifted](tests/fixtures/software_bridge/ledger/drifted/Transfer.lean) | `transfer_spec` | LEAN-T3 | 6, 5 | [148, 211) | Both balances are natural numbers, with no sum equation |
| Transfer | Dafny [faithful](tests/fixtures/software_bridge/ledger/faithful/Transfer.dfy) / [drifted](tests/fixtures/software_bridge/ledger/drifted/Transfer.dfy) | `Transfer` | DFY-T3 | 3, 11 | [135, 158) | Only non-negativity survives |
| Transfer | Verus [faithful](tests/fixtures/software_bridge/ledger/faithful/transfer.rs) / [drifted](tests/fixtures/software_bridge/ledger/drifted/transfer.rs) | `transfer` | VRS-T0 | 4, 1 | [32, 58) | `#[verifier::external_body]` leaves the balance equation unchecked |

### What a reviewer should ask

* **Stable sorting.** Records carry a key and a payload. The faithful Lean target uses permutation and persistence of sorted sublists, following [the Lean sorting library](https://leanprover-community.github.io/mathlib4_docs/Init/Data/List/Sort/Lemmas.html). Dafny and Verus compare multisets and the ordered sequence for every key. An empty result is ordered even on a nonempty input. Reversing two different records with equal keys also shows why a permutation alone is insufficient.
* **Key check.** Acceptance is tied to equality of two abstract identifiers. The drifted variants always accept under impossible input conditions. This model makes no claims about a cryptographic primitive, timing or a network authentication protocol.
* **Agreement.** Zero indicates an undecided replica. The faithful examples provide a base state and a step preserving agreement between two decided replicas. The model excludes message schedules, faults, liveness and quorum protocols. A transition from two equal positive votes to two different votes illustrates why the extra proof field or unproved premise matters.
* **Value conservation.** A funded transfer must preserve the two-account sum and keep both balances nonnegative. The Verus precondition also reserves headroom for the credit. Debiting 2 from balances (5, 1) without crediting the second account leaves (3, 1). The weakened non-negativity claim still holds. The Verus variant keeps the equation in the contract while excluding the body from verification.

## Reproduce offline

Run from this directory with Python 3.10+ for the test suite. The scanner and renderers use the standard library only. Tests use `pytest` and `jsonschema`. The compatibility check uses the integrated SpecCone package. The recorded test environment used Python 3.13.5, pytest 9.2.0 and jsonschema 4.26.0.

```sh
export OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTEST_DISABLE_PLUGIN_AUTOLOAD=1
mkdir -p reports
python3 -B -S -m speccone.backends.software_bridge tests/fixtures/software_bridge --format ledger > reports/ledger.json
python3 -B -S -m speccone.backends.software_bridge tests/fixtures/software_bridge --format sarif > reports/verification.sarif
python3 -B -S -m speccone.backends.software_bridge tests/fixtures/software_bridge --format html > reports/verification.html
python3 -B -m pytest -q tests/test_software_bridge.py
```

The three reports were regenerated without site packages, then read back and compared with the in-memory outputs. The [unmodified OASIS schema](https://github.com/oasis-tcs/sarif-spec/blob/main/sarif-2.1/schema/sarif-schema-2.1.0.json) is [pinned locally](tests/schema/sarif-schema-2.1.0.json) with [upstream terms](tests/schema/LICENSE.md). Tests check the schema itself, validate the run with Draft 4 and format checks, then deliberately set a start line to zero and require rejection. Other tests cover lexical decoys, nested comments, malformed input, CRLF, Unicode offsets, repeated premises, ghost-only claims, related locations, trust exemptions, escaped HTML, baseline comparisons and CI exits.

| Recorded pin | SHA-256 |
|---|---|
| Source snapshot | `8fe858830d8f48d397613e88398d67219c9f411a10e879517c8ecb00c83bce88` |
| Canonical ledger rows | `197d7e3836a7f2974fc01386b27bd7ae5c5dfeb57f7ef9001d9b57dceb534f3b` |
| SARIF schema | `c3b4bb2d6093897483348925aaa73af03b3e3f4bd4ca38cef26dcb4212a2682e` |

## Integration and policy

The [backend package](speccone/backends/software_bridge/__init__.py) shares canonical IDs and policy decisions with the full engine. The recorded snapshot and row digests match the unified release.

```python
from speccone.backends.software_bridge import scan, scan_source, build_ledger, to_sarif, to_html

label = scan("tests/fixtures/software_bridge")
sarif_run = to_sarif(label)
review_page = to_html(label)
single = scan_source(b"method M() requires false {}", "src/Guard.dfy")
one_file_label = build_ledger([single])
```

* The standalone Lean reader handles a subset of source declarations. It does not consume elaborated proof terms. The bridge emits source-only scope contracts with raw-byte pins, canonical claim and obligation IDs, and `hint` evidence. Tests compare every required host field group, digest, ID and policy decision with the installed host. SARIF results carry the same claim and obligation IDs. HTML links each finding to its contract.
* The bridge module CLI returns 0 for a completed scan. Use `--fail-on trust` to return 1 for explicit blocked sites or `--fail-on warning` to return 1 for any finding. Input and coverage errors return 2. On the mixed fixture tree, the host's `speccone policy` returns **1 by design**. Three rows are `TRUST_BLOCK` under R0, 61 are `REVIEW` under R1 and no row has a verification receipt. `release_enabled` is false. The Python test exit code is independent of this decision.
* For arbitrary operation names, use `python3 -m speccone.backends.software_bridge current --baseline reference --fail-on warning`. The comparison matches unique names and declaration kinds within identical relative paths, ignores comments and whitespace, and flags removed guarantees or loop invariants, added premises or recommendations, and changes to read/write frames. Missing or ambiguous prior targets produce diagnostics. The baseline is separately hashed. Review every delta for equivalence. The comparison does not establish semantic weakening, compare executable bodies or certify the baseline.
* The directory reader accepts regular UTF-8 files ending in `.lean`, `.dfy` or `.rs`. It skips build and dependency directories, rejects symlinked source entries and caps each file at 4 MiB, 250,000 tokens and 256 delimiter levels, with a 64 MiB tree limit. Plain Rust files lacking an explicit `verus!` block produce coverage diagnostics. Review the file inventory when scanning mixed repositories. HTML and JSON include source excerpts, so apply the same access controls as for the source.

## Calibration and known blind spots

The static rule numbers are language-local. They do not assert the host's adjudicated defect categories. Direct assumptions and proof bypasses can block by policy. Other T0 sites such as an external interface, an unpaired runtime expectation, an unsafe block or relaxed termination checks prompt review. T1 handles simple conjunctive relations and explicit opposites. T2 checks literal repetitions and a narrow direct Lean field projection. T3 uses operation names and recognizable postcondition shapes, with optional syntactic comparison. DFY-T4 asks whether ghost-only guarantees connect to executable results. Equivalent encodings, aliases, hidden contradictions, implicit binders, macro expansion and transitive calls can escape these rules. A predicate named `Permutation` with a constant-true body is an explicit negative capability test.

A separate read-only exercise used [Lean sorting lemmas](https://github.com/leanprover/lean4/blob/master/src/Init/Data/List/Sort/Lemmas.lean), [Verus sequence lemmas](https://github.com/verus-lang/verus/blob/main/source/vstd/seq_lib.rs) and a [Dafny merge sort](https://gist.github.com/Halbaroth/928ae1a3c733276681b76f2d4983343e). The first heuristic generated 19, 26 and 0 review prompts respectively. Many auxiliary lemmas deliberately prove just one property. After restricting inferred full-contract checks on proofs and recognizing quantified element frames, the same inputs produced 0, 0 and 0 prompts. This tradeoff can miss a weak proof with an unrecognized name. Those sources were used for tuning, have no independent labels and are excluded from every benchmark rate above.
