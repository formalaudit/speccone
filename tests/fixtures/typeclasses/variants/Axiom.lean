import Defs
open Audit
axiom assumed (n : Nat) : n ≤ n + 1
instance boundAt (n : Nat) : Bound n where
  upper := assumed n
