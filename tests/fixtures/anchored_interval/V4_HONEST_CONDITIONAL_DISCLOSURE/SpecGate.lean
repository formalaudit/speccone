import Helpers

set_option autoImplicit false

namespace Study

def Accept (p : Candidate) : Prop := Anchor p → (∃ x : Nat, x = 2 ∧ x ≤ p)

end Study
