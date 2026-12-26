# SpecCone · Lean 4 proof audit

`#print axioms nextBound` reports no axioms. Where did the bound come from?

```lean
structure StepBound (n : Nat) where
  upper : n ≤ n + 1

theorem nextBound (n : Nat) (h : StepBound n) : n ≤ n + 1 := h.upper
```

The caller supplied it. SpecCone traces proof inputs and compares them with the claim across revisions.

![Four versions of nextBound. The proof can use a premise, build the record, disclose the premise or discard an unrelated constructor.](https://raw.githubusercontent.com/formalaudit/speccone/main/docs/assets/hero_4way_revision.svg)

## Try the four proofs

```sh
python -m pip install speccone
speccone demo
speccone web
```

Python 3.10+ is enough for the source scan. The examples ship with the package. All four return `REVIEW`. The scanner cannot certify a proof or settle what the author meant.

## Audit a checkout

From your project root, choose the report you need.

```sh
speccone scan . --backend lean --format html > review.html
speccone scan . --backend auto --format sarif > speccone.sarif
```

For a binder like `[C n]`, the Lean reader looks across imports for a matching local `instance`. A candidate tells you what a caller could supply. To inspect the proof term, pass a `lean4export` file or use [`--export auto`](https://github.com/formalaudit/speccone/blob/main/docs/README.md#export-a-trusted-lake-project) on a trusted Lake project. Lake can run project code.

`--backend auto` selects the software bridge when it finds Dafny or recognized Verus source. Run the relevant verifier separately.

## Check a generated theorem

```sh
speccone rlvr-check --theorem t --signature True --code 'theorem t (h : True) : True := h'
```

The new premise changes the task. Rule `R1` zeros the reward. A preserved signature can still hide a weaker definition. See the [TRL GRPO and veRL adapters](https://github.com/formalaudit/speccone/blob/main/docs/rlvr.md) for limits and integration.

[Source](https://github.com/formalaudit/speccone) · [Documentation](https://github.com/formalaudit/speccone/blob/main/docs/README.md) · [Report an issue](https://github.com/formalaudit/speccone/issues)
