import Proofs
open Audit
theorem checked (n : Nat) [inst : Bound n] : n ≤ n + 1 := inst.upper
