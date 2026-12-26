# Rule reference

Severity determines the order of review. Rule IDs do not label mathematical defects. A `source_guess` can be wrong about notation, imports, scope or overloads. An `export_observed` edge describes a supplied term and says nothing about necessity.

Lean SARIF reports omit rule links by default. To add them, set `SPECCONE_HELP_BASE_URL` to the full HTTPS address of a public copy of this page after checking that it opens while signed out. Use a DNS name and omit credentials, query strings and fragments. The renderer appends each heading as a fragment (for example, `#s1`) without contacting the site. In Python, `sarif(report, help_base_url=...)` overrides the environment. An empty string disables links.

## S0

Check reachable axiom declarations, placeholders, unsafe features and guards on totalized operators. A local custom axiom or placeholder on the selected dependency path blocks artifact trust. Operation hints alone do not. Review the active branch, operand type and sign assumptions.

Quoting a Lean name does not call it. The recursive modifier on `meta partial def` is exempt from S0 errors. Other `partial` definitions, `unsafe` and real holes inside metaprograms remain visible. A subtype separator `//` and the positive decimal in `44 / 0.529177210544` produce no division warning.

## S1

Ask where a hypothesis record is constructed. Check the producer’s remaining parameters, resulting indices, intermediate transformations and uses in other roots. A constructor declaration defines a way to build the record given its fields. That declaration alone supplies none of those fields. An empty slice need not be a problem in a proof by contradiction.

For `[C n]` with a project-defined class, S1 flags a missing independent instance at the requested indices. Check imports, scope and prerequisites in [`local_instances`](evidence.md#local-typeclasses). A missing candidate doesn't prove the class is empty.

## S2

Follow a proof field from the original binder through helpers, applications and projections. Distinguish a result that is already an input from a real deduction using that input. A branch which consumes a field does not establish that every proof needs it.

For a typed subtype binder, direct forwarding such as `s.val.bound` is a source guess. The reader checks the outer binder and the record's proof field. This rule alone cannot follow arbitrary wrappers or establish transport through an equality.

When S1 flags a class binder, S2 points to a direct projection such as `inst.upper`. A visible independent candidate clears these source warnings. An export can still show the projection as a note.

## S3

Separate a reflexive equality, the unfolding of a proposition, and a theorem of the proposition. Labeled expansions are inventory notes even without a second theorem. A partial formalization may intentionally record statements alongside proofs of auxiliary results.

## S4

Inspect the representation, required invariants and proved bridges. Source vocabulary is only a navigation aid. A scalar, an overloaded name or a large import list cannot establish an algorithm, representation theorem or complexity guarantee.

## S5

Check the order of binders and what each witness is allowed to see. A witness for a single input can depend on that input in an offline problem. A policy shared by different entry points must agree on equal observations. The quantifier tree records possible dependencies. It cannot infer the intended information model.

## S6

Check whether a small construction meets the promised range. Empty types, proof irrelevance, singleton data and a zero parameter have different meanings. A specialization may be legitimate.

## unresolved_mapping

An absent, ambiguous, readback-only or documentation-based match leaves the mapping open. Only a reviewed, version-bound material reporting conflict can make a T8 decision. Use `--mapping` for explicit many-to-many alignment.

## Taxonomy

Signals can suggest several mechanisms. The policy uses T1 missing construction, T2 supplied conclusion, T6 readback, T3 uniformity, T5 algorithmic scope, T4 domain, T7 other premise or boundary change, and T8 reporting, in that order. A reviewed reporting-only problem is assigned T8 separately. Unresolved predictions have no adjudicated tag.
