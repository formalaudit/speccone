import SpecGate

set_option autoImplicit false

namespace Study

theorem certified : Accept entry :=
  ⟨⟨⟨2, rfl, by decide⟩⟩, fun a => ⟨a.point, a.fixed, a.upper⟩⟩

end Study
