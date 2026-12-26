import SmoothParallelV400.SpecDefs
import Mathlib
open SmoothParallelV400
open scoped BigOperators Classical

example : ∃ D : MeanDepthDisintegration 1 1, ∃ x : D.XIdx,
    D.depthQ x = 1 ∧ D.condKL x = 0 ∧ (1 : ℝ) / 2 < D.depthQ x := by
  let D : MeanDepthDisintegration 1 1 := {
    XIdx := Unit
    f2n := fun _ => 1
    fn := fun _ => 1
    depthQ := fun _ => 1
    condKL := fun _ => 0
    halfMass := fun _ => 1
    hn_pos := le_rfl
    hf2n_nonneg := fun _ => by norm_num
    hf2n_sum := by simp
    hfn_nonneg := fun _ => by norm_num
    hfn_sum_le := by simp
    hfn_pos_of_f2n := fun _ _ => by norm_num
    hdepth_pos := fun _ => by norm_num
    hdepth_le_one := fun _ => le_rfl
    hhalf_ge_inv_e := fun _ => by
      simpa using Real.exp_le_exp.mpr (by norm_num : (-1 : ℝ) ≤ 0)
    hkl_ge_depth := fun _ => by
      have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      simp [h]
    hblock_entropy := fun _ _ => by
      have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      simp [h]
  }
  refine ⟨D, (), rfl, rfl, ?_⟩
  change (1 : ℝ) / 2 < 1
  norm_num
