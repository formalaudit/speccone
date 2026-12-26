import NegCurvBilliardOpenPeriodic.PeriodTwoAndSlits
open NegCurvBilliardOpenPeriodic NegCurvBilliardOpenPeriodic.PeriodTwoAndSlits

example : ∃ x y : ℝ, InSlitBaseStrict (θOfX 2 x) (uOfY 2 y) ∧
    OnSlit 1 x y ∧ ρval 2 < y ∧ y < bWall 2 ∧
    ∃ sheet : ℝ → Bool, sheet 0 ≠ sheet 1 ∧
      IsSlitCoverLift (fun _ => x) (fun _ => y) 1 sheet := by
  obtain ⟨hh, hlo, hhi⟩ := nonoriLoop_slit_lift.2.2.2.1
  have hb := nonoriLoop_slit_lift.2.1 (Real.pi / 2)
  refine ⟨_, _, hb, hh, hlo, hhi, fun s => if s = 0 then false else true, by simp, ?_, ?_⟩
  · intro t _ hoff
    exact False.elim (hoff hh)
  · intro t _ σ _ hs _ _
    refine ⟨false, Filter.Eventually.of_forall ?_⟩
    intro s
    exact ⟨fun hlt => False.elim ((ne_of_lt hlt) hs.1),
      fun hgt => False.elim ((ne_of_gt hgt) hs.1)⟩
