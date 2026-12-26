import Std

def transfer (a b amount : Nat) : Nat × Nat := (a - amount, b + amount)

theorem transfer_spec (a b amount : Nat) (funded : amount ≤ a) :
    0 ≤ (transfer a b amount).1 ∧ 0 ≤ (transfer a b amount).2 ∧
    (transfer a b amount).1 + (transfer a b amount).2 = a + b := by
  simp only [transfer]
  omega
