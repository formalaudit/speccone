import MinkowskiPosCurv3Periodic.SpecDefs
open MinkowskiPosCurv3Periodic

example : ¬ Nonempty NAANAAFoldWitness := by
  rintro ⟨w⟩
  letI : Field w.K := w.fieldK
  have h := w.hAction w.r₁ w.r₁
  unfold piProj at h
  rw [w.hW_par w.r₁, mul_zero] at h
  exact zero_ne_one h
