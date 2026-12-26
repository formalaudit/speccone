import BrownErdosSosV200.Bundle
import BrownErdosSosV200.TemplateAndMantel
open BrownErdosSosV200

example : SpecGate.Gate07_BoundaryMinimizersProp35Stmt ∧
    ceilTwoSqrt 2 = 3 ∧ 2 = (3 - 1) ^ 2 / 4 + 1 ∧
    (IsReduced (disjointTriples 6) ∧ (disjointTriples 6).card = 3 * 2 ∧
     pCount 4 (disjointTriples 6) < 8 * 2 + 3 ∧
     pCount 5 (disjointTriples 6) < 8 * 2 + 3) := by
  obtain ⟨hr, he, h4, h5⟩ := disjointTriples_props 6
  refine ⟨Bundle.gate07_boundaryMinimizersProp35, by decide, by decide, hr, he, ?_, ?_⟩
  · rw [h4]
    decide
  · rw [h5]
    decide
