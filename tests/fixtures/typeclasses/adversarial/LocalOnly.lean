import Hidden
theorem unreachableLocal (n : Nat) [LocalBound n] : n ≤ n + 1 :=
  LocalBound.upper
