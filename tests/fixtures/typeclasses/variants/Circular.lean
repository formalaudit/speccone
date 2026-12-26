import Defs
open Audit
instance boundAt (n : Nat) [h : Bound n] : Bound n := h
