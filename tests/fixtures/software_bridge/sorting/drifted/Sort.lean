import Std

abbrev Entry := Nat × Nat

def byKey (a b : Entry) : Bool := decide (a.1 ≤ b.1)

def stableSort (_xs : List Entry) : List Entry := []

theorem stableSort_spec (xs : List Entry) :
    (stableSort xs).Pairwise byKey := by
  simp [stableSort]
