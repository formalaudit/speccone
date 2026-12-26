# Evidence and decision contract

## Anchors

Run `speccone scan project --mapping project/speccone.json --format ledger`. The mapping is a JSON array. File paths are relative to the scanned directory. The example below maps two entries to a single claim about a common threshold.

```json
[
  {
    "file": "Claim.md",
    "quote": "A single threshold works for both inputs.",
    "clause": "threshold",
    "roots": ["Demo.left", "Demo.right"],
    "scope": "full",
    "direction": "coverage",
    "shared_group": "threshold",
    "allowed_observations": ["public parameters"]
  }
]
```

Use repeated rows for independent clauses, including multiple clauses on the same root. Use a separate `direction` of `disclosure` for release statements. An empty roots array records a documentary obligation with unresolved mapping. Scopes are `full`, `reduction`, `partial` and `unclear`. An optional `start` is the exact byte offset for a repeated quote. Optional `sha256` pins the file. Optional `qualifier` must occur inside the quotation. A mapping never grants a review or a receipt.

The ledger binds raw-byte SHA-256 digests of project sources, selected documents, the toolchain, dependency files and any requested export. Claim identities include the half-open UTF-8 span and qualifier digest. Obligation identities add the directed contract and binder scope. Arguments and expression numbers only identify occurrences within one export. Structural digests replace numeric references with child digests. The canonical encoder follows [RFC 8785](https://www.rfc-editor.org/rfc/rfc8785) conventions for key ordering and binary64 rendering, rejects duplicate JSON keys and nonfinite numbers, and encodes integers outside the safe range as decimal strings. Use strings in input for large identifiers.

## Changes in the statement and disclosure

`diff --json` lists `parameters_added` and `parameters_removed` when both source headers parse. The inventory preserves binder names, kinds and tokenized domains, including lambdas inside a hypothesis. Section inputs follow type references and `include` or `omit` directives. An unused outer variable shadowed by a quantifier does not enter the theorem's type.

A mapped change from `full` to `partial` or `reduction` creates one narrowing candidate per clause and root. `disclosure_candidate` records a unique reachable source axiom, projected input, unresolved local instance or sole remaining input, in that order. Ties stay at clause level. This association is a review hint. The scope comes from the mapping, and disclosure leaves trust violations in force.

## Trace and reverse index

`ExportIR.spec_closure(root)` takes theorem types, transparent definition bodies and constructor constraints. `proof_closure` includes proof values, opaque bodies when supplied and recursor rules. `provenance_edges` records their origins. The scoped walker `bindings` distinguishes multiple occurrences of the same de Bruijn node. `trace` propagates actual arguments, let values and record components and follows recursor rules. The [return walk](export-flow.md) reports provenance separately from the broader argument audit. It stops at symbolic recursion, budget limits and unsupported terms. Use `--repo` to bound cross-call expansion by names in project source. This boundary is a heuristic, not a verified library manifest.

`ReverseIndex` inspects declarations throughout the project. Source syntax identifies instances and candidate indexed producers. Exported terms identify constructor applications, choice and helper references. A common caller supports follow-up inspection. The index does not certify coverage or a specific data transfer merely because two names co-occur. Check the argument edges. A direct projection path is a may-flow result.

## Local typeclasses

For a project-defined class, look up the binder in `headlines[root].local_instances` or the corresponding ledger row. Check the indices, declaration sites and reasons for excluding candidates. A `local instance` in an imported file is out of scope. A cycle of instances alone cannot supply its own starting point. If the search exhausts its budget, the unresolved target stays `unknown`.

A candidate shows what a caller could supply. The theorem can still use its own bracketed parameter. The dossier separates `instance_candidate_edges` from explicit `source_edges` and observed `export_edges`. Candidate edits can change the source closure digest. In a diff, compare `old_instances` and `new_instances` alongside `root_proof_changed`.

## Automatic export

For `scan --export auto`, read `auto_export_status` and `evidence_tier` in the JSON report or the ledger's `auto_export` object.

| Status | Evidence tier | What the reader saw |
| --- | --- | --- |
| `ok`, `cache_hit` | `kernel_export` | The requested theorem bodies in a fresh or cached stream |
| `no_lakefile`, `missing_tool`, `timeout`, `failed` | `source_fallback` | Source only. Inspect the diagnostic for the cause. |

An export records elaborated terms. It cannot establish that they match the current source or replace an independent replay.

## Protected decisions

[policy.json](../speccone/policy.json) contains ordered R0–R9, enumerations, stable ID fields and required ledger groups. `classify` is a pure policy function for already trusted inputs. Use `adjudicate` to assemble evidence in an audit-controlled process, never accept policy axes from a project.

1. Select a current ledger row and freeze the original scope, binder tree, goal, environment and allowed observations. `ledger.bind_contract` checks the row against a `contracts.Contract`. A W1–W4 contract fixes one expected goal and proof polarity. A textual scope-only contract permits exploratory examples only.
2. `Dossier.from_layer1` can take the bound contract. Stage A produces an alignment hypothesis. For formal targets Stage B supplies a proof body and evidence metadata under that frozen goal. Stage C has a separate request without the flags. The result is a `model_vote` and remains `REVIEW`. Unbound examples stay `syntax_only`.
3. A separately provisioned checker can implement `contracts.replay(target, body_bytes, checker)`. The checker must own the clean environment, synthesize the named declaration, compare its actual elaborated type and context with the protected target, and replay the complete dependency closure. Its response must match the pins and all required receipt fields. The axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`. Missing, timed-out or stale results stay unchecked. A definite rejection blocks trust. The Python adapter checks bindings. It cannot authenticate a dishonest callback.
4. Supply independent `Review` records and replay output to `adjudicate`. Formal conflicts need a negative receipt for a material obligation. The disclosure branch requires a complete same-snapshot inventory with a reviewed digest. `HONEST_PARTIAL` acknowledges the declared limitation. It cannot fill a full-proof requirement. Disagreement forces review.
5. `release` evaluates a nonempty externally protected list of obligation IDs against trusted in-memory decisions. Approve reductions only by explicit ID. The CLI never automatically releases a project. Positive receipts in a shared group must include a checker-supplied `shared_witness_hash`. Release requires that hash, the representation and the allowed observations to agree across all entries in the group.

| Witness | Check the precise direction |
|---|---|
| W1 · vacuity | Is a witness required on this admissible slice? A negative theorem may deliberately exclude it. |
| W2 · causality | A bad fixed table and the absence of every compliant strategy are different claims. |
| W3 · domain or output | Check the requested inclusion direction. A bad possible output does not refute existence of a good one. |
| W4 · removability | A removable premise, a stronger theorem or singleton data alone do not refute a contract. |

## Finite strategies

For one deterministic decision, intersect the allowed actions of all worlds with the same observation. A common action for each reachable class is exactly a policy on those observations. Bits start at zero in the listed action order.

```json
{
  "world_ids": ["x", "y", "z"],
  "action_ids": ["a", "b", "c"],
  "observation_class": ["public", "public", "public"],
  "allowed_action_bitsets": [3, 6, 5],
  "admissibility_proofs": ["row x", "row y", "row z"],
  "enumeration_coverage": true,
  "reference_binding": "explicit toy table"
}
```

```sh
speccone uniform table.json > certificate.json
speccone uniform table.json --verify certificate.json
```

Here each pair intersects, but the intersection of all three is empty. For each of the k actions the solver retains a row excluding it, then deletes redundant rows. At most k rows remain. Minimality is by inclusion. The verifier recomputes class membership, coverage, each exclusion and the effect of removing any retained row. An empty world list has the empty policy. The action universe must be nonempty.

Use `shared_witness.combine` on `(entry_id, shared_group, problem)` tuples with the same action universe and reference. Row identifiers are namespaced and observation classes remain shared. Completeness and admissibility are supplied premises. The checker verifies the explicit finite table only. Sampled, multi-round and probabilistic models are outside this interface.

## Appendices

`formalization.yaml` outputs a YAML 1.2 fragment under the optional [alignment section](https://github.com/mathlib-initiative/formalization.yaml). Merge it into the author-maintained file. `palomar` emits a local JSON scope appendix. [Palomar submission requirements](https://palomar-registry.org/how-to-submit) also include human-supplied metadata, a pinned repository revision and Comparator configuration. Neither adapter submits anything.

## Proof identities and constructor discharge

`source_proof_closure_digest` hashes the resolved declaration graph, including each member's text, signature, context, imports and labelled edges. The graph uses named nodes in canonical order, so cycles require no depth cutoff. Source resolution is approximate. Macros and ambiguous names can hide edges. `export_proof_closure_digest` hashes the complete reachable graph of supplied types, values, recursor rules and missing boundaries. Structural term hashes use child hashes in place of local IDs. The row's `proof_closure_digest` incorporates both graphs when supplied. `proof_cache_key` also binds the snapshot pins.

Pass a mutable mapping as `cache=` to `ExportIR.trace` for reuse. The key includes the raw stream hash because events carry local expression IDs. Missing members and incomplete traces cannot populate the cache. An unrequested trace, a partial trace with unknowns, a supported may-flow and a successful replay are separate states.

A revision must match the original claim and preserve the non-discharged inputs. A backward slice starts at the returned term and follows projection receivers and actual arguments. When available, a separate export slice follows beta and let reduction through the result. Disconnected producers and unused intermediate terms yield `dead_constructor_unlinked` warnings. An unresolved export slice leaves `export_discharge_unknown`. Producer inventories are project-wide search results. Both slices describe a restricted fragment without elaboration or authentication.

## Captured checker reports

Use `speccone preflight DIR --root NAME --receipt capture.json`. Select additional targets by repeating `--root`. Generate the current `snapshot_id` with the same selection and export using `scan --format ledger`. A capture has the following fields.

| Field | Required input |
|---|---|
| `schema` | `speccone.check/1` |
| `tool`, `version` | Checker and supported format from the table below |
| `snapshot_id` | Current 64-digit hexadecimal digest |
| `exit_code` | Actual integer process status |
| `global_axiom_violations` | Explicit JSON array from the global check |
| `report` | Parsed report object or array |
| `timed_out`, `import_only` | Optional booleans. Either true precludes acceptance. |

| Tool | Capture version and required report |
|---|---|
| SafeVerify | `b291b588a53999a7e837dda61c7dbfe8c550c814`. Nonempty array of name/outcome pairs with target and solution info, matching kinds, explicit axiom lists and null failure mode. Each selected theorem must have its own entry. See [outcome fields](https://github.com/GasStationManager/SafeVerify/blob/b291b588a53999a7e837dda61c7dbfe8c550c814/SafeVerify/Types.lean#L49-L56) and [serialization](https://github.com/GasStationManager/SafeVerify/blob/b291b588a53999a7e837dda61c7dbfe8c550c814/Main.lean#L438-L452). |
| Palomar | `1` or `2` matching the numeric schema. Supply `--commit` with a 40-digit revision. Check [source identity](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/scripts/workflow_inputs.py#L56-L69), [completion, comparison and kernel attempts](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/scripts/verify_submission.py#L7569-L7661). This adapter requires accepted con-ron evidence. |
| nanoda_bin | `checked-count/1` requires a complete success line in `nanoda_bin`, matching positive `declarations`, `targets`, per-target `axioms` and `export_axioms`. `4k/1` consumes an archived report with nested `export` and requires `--export` for the decompressed digest and independent declaration count. Both require actual exit status in the outer capture. |

Exit 0 means `observed_pass` for the indicated scope. Exit 1 signals rejection. Exit 2 means missing or unsupported evidence or invalid input. A saved file cannot establish its own origin. All three outcomes leave artifact trust at `NOT_CHECKED`. See [test captures](../tests/test_receipts.py).

## Protected replay payload

Freeze the auditor's `ProtectedTarget` as JSON, including the nested contract. Use `speccone replay payload.json --target frozen.json` with a separate `speccone.replay/1` object containing exactly `schema`, `target_sha256` (canonical digest of the target object) and `proof_body`. No executable can be selected by the payload. The standalone command validates the binding and returns `not_checked` with exit 2 because it ships without a checker. An independently managed process may call `replay_worker.check_payload(..., checker=...)`. Only the operator supplies that callable and protects the frozen file.

A checker response must match `lsa.receipt/2.1`, including `refute_name` from the frozen proof name and the current closure digest. The parsed axiom report must contain a single complete record bound to that same name. An explicit statement of axiom freedom is valid with an empty inventory. A blank report, empty bracket list or unrelated example fails.

## Preserving author metadata

The default `formalization.yaml` output stays a standalone fragment. To append to an existing file, install the optional `manifest` extra and supply a local copy of the [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json) pinned by SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.

```sh
speccone manifest DIR --manifest DIR/formalization.yaml --schema v0.4.schema.json > candidate.yaml
```

The adapter checks the explicit version, validates before and after, and preserves the input byte prefix. Duplicate keys, aliases, existing alignment data, unrelated schemas and ambiguous documents require manual merging. Always direct output to a new file.

## Reading cross-language and rollout output

Both scan engines return a `ledger` in JSON mode. Request `--format ledger` for the ledger alone. Verify the `schema` and recompute the canonical digest of `rows` before comparing downloaded evidence. A digest only identifies the bytes under comparison. The protected process still has to decide which inputs and reviewers to trust.

| Evidence | How to interpret it |
| --- | --- |
| Full Lean scan | A statement cone records definitions in a type. A proof cone reaches helpers in proof bodies. A transitive change can alter the latter while the former stays fixed. |
| Software bridge | `reference` records a source signature. `reference_provenance` is `unreviewed`. An observation includes a file hash, byte interval and language. No proof closure is inferred. |
| Rollout decision | `signature_hash` refers to lexical header tokens. A hard rejection enforces task policy. An advisory can be a legitimate conditional proof. |
| Web demo | A card describes the synthetic edit. The row's `outcome` remains authoritative for interpreting what the scanner knows. A `P0_SIGNAL` is a request for inspection. |

For example, the [fourth revision](../speccone/snapshots/v4_dead_constructor_trap/Main.lean) contains a constructor that is reachable by name. Its value is unused. The paired diff records `dead_constructor_unlinked` and a new premise, while a search for the constructor alone would miss the change in the result. [The regression](../tests/test_adversarial_e0.py) checks both events. The [software bridge](software-bridge.md) and [rollout gate](rlvr.md) have separate rule namespaces.
