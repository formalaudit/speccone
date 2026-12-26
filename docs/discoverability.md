# Finding the evidence for a Lean 4 theorem

A search for the theorem name can miss the line that proves it. In the
[repaired example](../speccone/snapshots/v2_repaired_pass/Main.lean),
`nextBound` returns a field. The call to `Nat.le_succ` lives in
[Repair.lean](../speccone/snapshots/v2_repaired_pass/Repair.lean#L3).

Use `speccone diff old new --json` to compare the proof and its dependencies.
For an autoformalization, pair the theorem with the sentence it was meant to
capture. The [mapping format](evidence.md#anchors) keeps the two together.

If you have the elaborated proof, the [export reader](../speccone/export_ir.py)
can trace a projection back to its binder. A trace can stop at an imported
function. Check its unresolved edges before relying on a result.
