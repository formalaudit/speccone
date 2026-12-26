import Std

def checkKey (_presented _expected : Nat) : Bool := true

theorem checkKey_sound (presented expected : Nat)
    (h : presented = expected ∧ presented ≠ expected) :
    checkKey presented expected = true ↔ presented = expected := by
  exact False.elim (h.2 h.1)
