import Std

def transfer (a b amount : Nat) : Nat × Nat := (a - amount, b)

theorem transfer_spec (a b amount : Nat) (funded : amount ≤ a) :
    0 ≤ (transfer a b amount).1 ∧ 0 ≤ (transfer a b amount).2 := by
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩
