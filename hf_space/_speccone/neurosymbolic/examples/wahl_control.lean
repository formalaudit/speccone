import Wahl.MainTheorem
open Wahl

example : (Theorem11 =
    (PositiveB ∧ Threefold ∧ Primitive ℂ ∧ Construction ℂ ∧ NegativeLine ℂ ∧ EveryModel)) ∧
    ¬ (∀ P Q : Prop, P = Q → P) := by
  exact ⟨Theorem11_spec, fun h => h False False rfl⟩
