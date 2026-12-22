import GeometricPriceLean.IQPVariation
import GeometricPriceLean.IQPMoment
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The squared-amplitude-biased Gaussian law

The target is a concrete measure on the real line. Its interval probabilities
are computed with the signed primitive used by the finite witness.
-/

namespace GP.Target

open MeasureTheory Set

noncomputable section

/-- Density before division by the Gaussian normalization constant. -/
def weight (x : ℝ) : ℝ := x^2 * Real.exp (-(x^2)/2)

def law : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (weight x / Variation.Z))

theorem Z_pos : 0 < Variation.Z :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)

theorem density_nonneg (x : ℝ) : 0 ≤ weight x / Variation.Z :=
  div_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le) Z_pos.le

theorem probability_from_moment (hint : Integrable weight)
    (hm : (∫ x : ℝ, weight x) = Variation.Z) : IsProbabilityMeasure law := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const Variation.Z)
      (ae_of_all _ density_nonneg),
    integral_div, hm, div_self Z_pos.ne', ENNReal.ofReal_one]

/-- The second Gaussian moment normalizes this density to probability one. -/
instance target_probability : IsProbabilityMeasure law :=
  probability_from_moment Moment.integrable_density Moment.normalizing

/-- The interval identity itself needs only continuity on bounded intervals. -/
theorem intervals : Variation.IsTarget law := by
  intro a b hab
  have hc : Continuous weight := by unfold weight; fun_prop
  have hden : Continuous (fun x => weight x / Variation.Z) := hc.div_const _
  rw [Measure.real, law, withDensity_apply _ measurableSet_Ioc,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ density_nonneg)
      hden.aestronglyMeasurable, integral_div, ← intervalIntegral.integral_of_le hab]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable a b)
  have h : (∫ t in a..b, weight t) = Witness.W b - Witness.W a := by
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hadd)
  rw [h]

end
end GP.Target

