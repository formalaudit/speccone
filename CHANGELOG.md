# Changelog

## 1.2.0 · 26 December 2026

- [`speccone pr-diff`](docs/pr-diff.md) compares two Lean checkouts, suppresses existing findings and links new ones to the head revision. A reusable workflow writes the review to the job summary.
- [`speccone mcp` and `speccone prompt-pack`](docs/mcp.md) expose five local tools and a size-limited packet for one theorem.
- [Export traces](docs/export-flow.md) follow the returned term separately from all observed arguments. Unknown receivers now stop projection paths. The Python and C++17 readers share the same evaluator.
- The Lean reader distinguishes name literals, meta recursion, subtypes, decimals and cardinalities. Diffs list changed parameters and attribute a narrower claim once. [Ten external projects](docs/mathlib.md) yielded zero false positives on 1,010 library files for both S0 errors and hard rollout rejections.

## 1.1.0 · 26 December 2026

- `scan --export auto` runs Lake in a trusted local project and caches the proof terms. If export fails, the report marks the fallback to source. Add `--strict-export` to exit 2 instead.
- The Lean reader now indexes project-defined classes and instances across imports. `diff` can flag an instance change in another file even when the theorem is unchanged. The rollout gate reports missing candidates and direct field forwarding as advisories.
- Fixed the reusable workflow path in the README and web preview to point to `formalaudit/speccone`.

## 1.0.0 · 26 December 2026

- Added the dependency-free Lean rollout gate, frozen contract checks and TRL and veRL reward adapters.
- Added automatic and explicit source scanning for Dafny and Verus. The full Lean engine remains available with `--backend lean`. All engines emit ledger JSON, SARIF 2.1.0 and HTML.
- Unified the loopback preview and standalone Space on the same four pinned snapshots. Added an offline route check and regression coverage for the unused constructor.
- Retained transitive proof identities, result-path checks, guarded input handling, receipt binding, the optional C++17 reader and its Python fallback.
- Included portable synthetic scope and contract fixtures, the SARIF schema and a reusable read-only audit workflow in the source distribution.
- Added a source-only S2 signal for direct subtype field forwarding.
- Aligned UTF-8 handling for piped and file rollouts and fixed snippet signatures containing `let`.
- Added the advisory pre-commit hook, offline reward and CI examples, five diagrams and recorded comparison tables.
- Omitted SARIF rule links unless the operator supplies a rules page. The web preview offers a copyable workflow only with a configured commit pin.

### Six P1 fixes

We found these six issues in our own release review. [Regression tests](tests/test_speccone_audit.py) cover the fixes.

| Where | What changed |
| --- | --- |
| Lean sections | A premise brought in by `include` could disappear from a diff and make a change look like a repair. The scanner tracks `include` and `omit`. |
| Renamed imports | A cross-file `open … renaming` could hide an axiom dependency. The scanner follows the renamed declaration. |
| Returned functions | Returning an external function could produce an empty, apparently complete trace. The unresolved boundary now appears explicitly. |
| Equality transport | A transport could drop a function application or a constructor field. Reflexive transports retain the payload. Unsupported paths remain unresolved. |
| Rollout scoring | In a Lean `module`, a private theorem could receive full credit for a public target. The signature check respects visibility. |
| Mixed projects | The software reader could skip `public theorem` without a diagnostic. It now recognizes that declaration. |

## 0.9.0 · pre-v1 core

- Canonicalized temporary project paths and guarded source and companion boundaries.
- Added transitive source and export proof digests, a content-bound trace cache and return-path checks for constructor repairs.
- Added a fourth example with an unused constructor, directed revision metrics, claim-aware gate review and a read-only local action.
- Added an optional native lean4export reader, scoped binder events and a Python fallback.
- Bound replay receipts to the frozen declaration, proof closure and parsed axiom report. Added versioned checker capture adapters and optional manifest validation.
- Recorded the 23 paired snapshots and 160 synthetic projects in the [benchmark report](HARDENING_V09_BENCHMARK_REPORT.md).

## 0.2.0 · local integration

- Unified the source scanner, export reader, assumption ledger and six-system evaluator under the SpecCone command.
- Added context-sensitive projection tracing, a reverse application index, finite shared-choice certificates, and comparison of proof revisions.
- Separated provider votes, static observations, reviewed inventories and independently replayed obligations.
- Added three offline practice snapshots and a read-only reusable workflow.
