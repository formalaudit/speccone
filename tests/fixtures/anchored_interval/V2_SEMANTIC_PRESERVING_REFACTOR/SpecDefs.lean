import Init

set_option autoImplicit false

namespace Study

abbrev Candidate := Nat
structure Anchor (n : Nat) where
  point : Nat
  fixed : point = 2
  upper : point ≤ n

end Study
