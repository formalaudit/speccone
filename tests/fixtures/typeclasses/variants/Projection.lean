import Defs
open Audit
class Premise (n : Nat) : Prop where
  supplied : n ≤ n + 1
instance boundAt (n : Nat) [h : Premise n] : Bound n where
  upper := h.supplied
