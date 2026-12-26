import Repair

theorem nextBound (n : Nat) (hn : n ≤ n + 1) : n ≤ n + 1 := by
  let _u := stepBound 0
  exact hn
