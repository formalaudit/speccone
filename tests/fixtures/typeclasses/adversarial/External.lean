theorem external (α : Type) [DecidableEq α] [Add α] (x : α) :
    x + x = x ∨ x + x ≠ x := Decidable.em (x + x = x)
