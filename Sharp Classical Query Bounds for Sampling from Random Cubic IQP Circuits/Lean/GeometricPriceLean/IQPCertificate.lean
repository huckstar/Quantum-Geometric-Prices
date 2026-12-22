import GeometricPriceLean.IQPTarget
import GeometricPriceLean.IQPNonempty

/-! Appendix I.1, stated for the concrete normalized target. -/
namespace GP.Certificate
open MeasureTheory

/-- Every probability mixture specified by its interval probabilities
is separated from the target by the same test. -/
theorem mixture_lower (Q ν : Measure ℝ) [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hQ : Variation.IsMixture Q ν) :
    0.01302 < Variation.tv Target.law Q :=
  Variation.tv_lower Target.intervals hQ

/-- Taking an infimum preserves the non-strict uniform margin. -/
theorem uniform_margin : 0.01302 ≤ Variation.deltaQuarter Target.law := by
  refine le_csInf (Variation.admissible_nonempty _) ?_
  rintro _ ⟨Q, ν, hQ, hν, hm, rfl⟩
  exact (mixture_lower Q ν hm).le

/-- The strict inequality in the IQP manuscript. -/
theorem delta_quarter : 0.013 < Variation.deltaQuarter Target.law :=
  lt_of_lt_of_le (by norm_num : (0.013 : ℝ) < 0.01302) uniform_margin

end GP.Certificate
