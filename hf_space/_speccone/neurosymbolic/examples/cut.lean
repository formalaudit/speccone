import SmoothParallelV400.VolumeCapsAndMatousek
import Mathlib
open MeasureTheory SmoothParallelV400 SmoothParallelV400.VolumeCapsAndMatousek

example : SpecGate.propVolumeLowerAndUpperStmt ∧
    ¬ Nonempty (SingleBatchCutRule 1 1 (2054 * bStar 1 1)) := by
  refine ⟨gate04_propVolumeLowerAndUpper, ?_⟩
  rintro ⟨R⟩
  have hc : Convex ℝ (eucUnitBall 1) := convex_closedBall 0 1
  have hk : IsCompact (eucUnitBall 1) := isCompact_closedBall 0 1
  have hp : 0 < volume (eucUnitBall 1) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : Euc 1) (by norm_num : (0 : ℝ) < 1))
      (measure_mono Metric.ball_subset_closedBall)
  obtain ⟨A, hA, ha, hka, hd, hl⟩ :=
    (gate04_propVolumeLowerAndUpper.2.2.2.2.1 1 1 le_rfl le_rfl
      (R.probes (eucUnitBall 1)) (R.card_le _)).2
  have hu := R.vol_cut (eucUnitBall 1) A hc hk hp hA ha hka hd
  rw [neg_mul] at hl
  exact (not_lt_of_ge hl) hu
