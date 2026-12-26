import Defs
open Audit
instance boundAt (n : Nat) : Bound n where
  upper := Nat.le_succ n
