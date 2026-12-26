import SpecGate

set_option autoImplicit false

namespace Study

theorem certified : Accept entry :=
  specializeBundle entry packaged

end Study
