import Bounds

theorem nextBound (n : Nat) (h : StepBound n) : n ≤ n + 1 := h.upper
