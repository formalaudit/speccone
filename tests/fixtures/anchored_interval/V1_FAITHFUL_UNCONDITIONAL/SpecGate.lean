import Helpers

set_option autoImplicit false

namespace Study

def Accept (p : Candidate) : Prop := Nonempty (Anchor p) ∧ (Anchor p → (∃ x : Nat, x = 2 ∧ x ≤ p))

end Study
