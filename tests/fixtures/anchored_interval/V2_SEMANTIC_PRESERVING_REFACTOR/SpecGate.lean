import Helpers

set_option autoImplicit false

namespace Study

def Accept (sample : Candidate) : Prop := Nonempty (Anchor sample) ∧ (Anchor sample → (∃ x : Nat, x = 2 ∧ x ≤ sample))

theorem realization : Accept entry :=
  ⟨⟨⟨2, rfl, by decide⟩⟩, fun a => ⟨a.point, a.fixed, a.upper⟩⟩

theorem packaged : Bundle (Accept entry) :=
  ⟨fun _ => realization⟩

theorem specializeBundle (item : Candidate) (e : Bundle (Accept item)) : Accept item :=
  forwardBundle (Accept item) e

end Study
