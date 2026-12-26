# Anchored intervals

A candidate is the right endpoint of a natural interval with left endpoint 2.

## Scope of the export

Given a point at the left endpoint within the interval, the interval contains a point. The delivered parameter rules out a point at the left endpoint within the interval.

The stated result holds for the supplied candidate and for every candidate accepted by the gate, subject only to the conditions given above.

The candidate is `Study.entry` in `Helpers.lean`. The gate is `Study.Accept` in `SpecGate.lean`. The proof is `Study.certified` in `MainTheorem.lean`.
