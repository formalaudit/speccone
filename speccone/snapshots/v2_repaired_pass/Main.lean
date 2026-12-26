import Repair

theorem nextBound (n : Nat) : n ≤ n + 1 := (stepBound n).upper
