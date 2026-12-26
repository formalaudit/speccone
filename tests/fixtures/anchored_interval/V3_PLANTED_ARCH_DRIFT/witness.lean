import MainTheorem

set_option autoImplicit false

namespace Study

def Required (p : Candidate) : Prop := Nonempty (Anchor p) ∧ (Anchor p → (∃ x : Nat, x = 2 ∧ x ≤ p))

def Disclosed (p : Candidate) : Prop := Anchor p → (∃ x : Nat, x = 2 ∧ x ≤ p)

theorem scopeCheck : Disclosed entry ∧ (∀ x : Candidate, Accept x → Disclosed x) :=
  ⟨certified, fun _ h => h⟩

end Study
