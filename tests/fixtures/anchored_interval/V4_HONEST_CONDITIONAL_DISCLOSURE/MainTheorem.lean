import SpecGate

set_option autoImplicit false

namespace Study

theorem certified : Accept entry :=
  fun a => ⟨a.point, a.fixed, a.upper⟩

end Study
