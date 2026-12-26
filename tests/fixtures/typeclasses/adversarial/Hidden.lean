class LocalBound (n : Nat) : Prop where
  upper : n ≤ n + 1
local instance here (n : Nat) : LocalBound n where
  upper := Nat.le_succ n
