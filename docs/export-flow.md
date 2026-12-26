# Reading the origin of an exported proof

Run `speccone trace proof.ndjson.gz Project.result --repo project`. The command reads the supplied export. It assumes a well-typed Lean term and cannot authenticate the file, replay the kernel or establish the truth of a theorem.

## Reading a result

Start with `resolution` and inspect `return_unknown`. Binder IDs distinguish equal display names and remain local to a particular export. Lean may reuse a binder label when sharing expressions across declarations.

| `resolution` | Evidence | Interpretation |
|---|---|---|
| `resolved_from_input` | `return_origins`, `return_binder_ids`, `return_binders` | The returned value reduces to a single root input or one of its fields. |
| `resolved_from_constructor` | `constructor`, `return_edges` | A concrete constructor or literal supplies the result. Every demanded data field and returned proof function was traversed without an unknown. Components can still use inputs. |
| `external_boundary` | `external_boundaries`, `boundary_kinds` | At least one return path reached an unsupported declaration. This label can coexist with internal blockers on other paths. |
| `unresolved` | `return_unknown`, `return_edges` | A supplied function, ambiguous branch, transport, recursion or resource limit can leave the origin open. |

For example, projecting the first element of `(x, opaqueProof)` can return `x`. Returning the entire pair forces both fields and stops at `opaqueProof`. With `outer (inner x)`, a demanded call to an opaque `outer` stops there. The list reports the first named blockers on explored return paths. It makes no claim about a globally minimum proof dependency set. A limited walk may miss additional blockers.

## Two questions, two walks

| Question | Ledger entry | Fields on the raw trace |
|---|---|---|
| What supplies the returned term? | `return_path` | `resolution`, `return_unknown`, `return_edges` |
| What was used anywhere in the proof? | `reachability` | `status`, `unknown`, `edges`, `input_calls` |

For `let _ := f n; n`, the return walk identifies `n`. The broader walk records `f` in `input_calls` even though its result is discarded. It also visits motives, unselected branches and arguments of opaque calls. `may_flow` indicates completion of this walk. For compatibility, `unknown` also includes named external stops encountered on the return path. Ledger `unresolved` combines blockers for policy evaluation. Only resolved returns with complete observations and closed, pinned proof graphs can enter the trace cache.

**Projection coverage changed.** On the [paired export benchmark](../HARDENING_V09_BENCHMARK_REPORT.md), 49 of 126 roots requested traces. Sourced projection events fell from **7,278 to 2,366**. The walker now stops when an unknown function returns a receiver of uncertain origin. Traversal order and the shared budget can also remove evidence. The missing 4,912 events cannot all be counted as corrected errors. Of the 49 returns, 45 stopped at external boundaries and four remained unresolved. None had a confirmed unique source.

## Reduction rules and limits

* For a demanded return, the evaluator can unfold any safe `def` in the export, including a library implementation or an abbreviation. With `--repo`, source declarations and their private or generated children also authorize theorem bodies. Matchers, cases/recursion wrappers, selected library combinators, direct projections and simple forwarding bodies may be interpreted outside that set. Without a project, safe theorem bodies in the stream are available too. Neither mode unfolds opaque declarations, missing bodies, axioms or unsafe definitions.
* Names in [the body list](../speccone/flow.py) grant permission to inspect a term. Its actual lambda slots, projections, constructors and rule bodies determine the result. A theorem outside the policy is an `external_theorem_boundary` even when its proof is present. For example, `le_trans` may itself return a typeclass field. Applying a function supplied in that field is an unresolved call.
* For the separate argument audit, library definitions outside the authorized set remain `external_definition_boundary` sites. This keeps the audit bounded when traversing discarded operands. An external definition can consequently occur in `unknown` while the return path in `return_unknown` points to an axiom in its body. An unavailable or unsafe definition can block both walks.
* Return evaluation delays arguments and lets. It forces the selected field of a constructor, retains extra arguments and follows the RHS of the matching recursor rule. It examines all alternatives of an unconstructed major premise. Alternative slots of distinct constructors stay separate. Unequal final alternatives give no unique origin. For a recursive induction hypothesis, symbolic descent stops as soon as a recursive call needs an unknown constructor.
* `Exists.elim` follows the eliminator and its continuation. The field number for the proof in an input existential can appear as `#1`. This is a path in a proof term. It provides no algorithm to extract a witness. `Classical.choose` and `Classical.choose_spec` reach the choice axiom in the standard export.
* Equality wrappers such as `Eq.subst`, `congrArg` and `cast` are interpreted from their bodies. Equality elimination requires an evaluated reflexivity constructor. A transported function still receives every suffix argument. A nonreflexive or unsupported equality cannot justify erasure. Empty elimination cannot identify the origin of arbitrary returned data.
* Both passes share the evaluation budget. `return_steps` and `observation_steps` count uncached evaluations. A cache key retains all enclosing binders referenced by the expression, including those in dependent types. The scanner uses 40,000 evaluations and the default field path limit of 16. Exhaustion and interpreter depth failures are explicit.

## Native execution

[The C++17 reader](../speccone/native/ir_walk.cpp) independently lowers exported lambda bodies and recursor rules into symbolic input, field, composition and application transfers. A call records its head, argument expressions and exact de Bruijn substitutions. The [Python implementation](../speccone/flow.py) derives the same transfers on demand. Both feed one context-sensitive evaluator. Unsupported shapes fall back to the ordinary term walk. Lexical binder matches alone cannot certify a return.

[Regression tests](../tests/test_export_combinators.py) compile a small local module with Lean 4.36.0, export it with `leanexport`, compare the transfer tables and full traces, and exercise malformed or incomplete synthetic inputs. Run `python -m pytest -q tests/test_export_combinators.py` with the toolchain and native build dependencies installed.
