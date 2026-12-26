import Std

def checkKey (presented expected : Nat) : Bool := decide (presented = expected)

theorem checkKey_sound (presented expected : Nat) :
    checkKey presented expected = true ↔ presented = expected := by
  simp [checkKey]
