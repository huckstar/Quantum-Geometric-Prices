import GeometricPriceLean.IQPVariation
import Mathlib.Probability.Distributions.Gaussian

/-!
# A Gaussian member of the admissible family

A Dirac mixing law at any real t produces mathlib's Gaussian with
mean t and variance 1/4. Consequently the infimum in the witness
argument is over a nonempty set for every choice of target law.
-/

namespace GP.Variation

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

/-- The rescaled primitive has the density of the variance-1/4 Gaussian. -/
theorem quarter_deriv (t x : ℝ) :
    HasDerivAt (fun u => Tail.primitive (2 * (u - t)) / Z)
      (gaussianPDFReal t (1 / 4) x) x := by
  have hlin : HasDerivAt (fun u : ℝ => 2 * (u - t)) 2 x := by
    simpa using (((hasDerivAt_id' x).sub_const t).const_mul (2 : ℝ))
  refine (((Witness.deriv_primitive (2 * (x - t))).comp x hlin).div_const Z).congr_deriv ?_
  have hnorm : Real.sqrt (2 * Real.pi * (1/4)) = Z / 2 := by
    rw [← div_eq_mul_one_div, Real.sqrt_div (by positivity)]
    rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    rfl
  rw [gaussianPDFReal]
  push_cast
  rw [hnorm, show -(x - t)^2 / (2 * (1/4)) = -(2 * (x - t))^2/2 by ring]
  rw [inv_div]
  ring

/-- Match every interval of the Gaussian to the primitive used in the
finite calculation. The shift is arbitrary. -/
theorem gaussian_quarter_interval (t a b : ℝ) (hab : a ≤ b) :
    (gaussianReal t (1 / 4)).real (Ioc a b) =
      Shape.seg Tail.primitive a b t / Z := by
  have hv : (1/4 : ℝ≥0) ≠ 0 := by positivity
  have hn : 0 ≤ ∫ u in Ioc a b, gaussianPDFReal t (1 / 4) u :=
    integral_nonneg (gaussianPDFReal_nonneg _ _)
  rw [Measure.real, gaussianReal_apply_eq_integral t hv, ENNReal.toReal_ofReal hn,
    ← intervalIntegral.integral_of_le hab, Shape.seg, sub_div]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => Tail.primitive (2 * (u - t)) / Z)
    (fun u _ => quarter_deriv t u)
    ((integrable_gaussianPDFReal t (1 / 4)).intervalIntegrable)

theorem dirac_mixture (t : ℝ) :
    IsMixture (gaussianReal t (1 / 4)) (Measure.dirac t) := by
  intro a b hab
  rw [integral_dirac]
  exact gaussian_quarter_interval t a b hab

theorem admissible_nonempty (P : Measure ℝ) : (admissible P).Nonempty :=
  ⟨tv P (gaussianReal 0 (1 / 4)), gaussianReal 0 (1 / 4), Measure.dirac 0,
    inferInstance, inferInstance, dirac_mixture 0, rfl⟩

/-- The lower bound now requires only the defining interval formula for
the target probability law. -/
theorem deltaQuarter_strict {P : Measure ℝ} [IsProbabilityMeasure P] (hP : IsTarget P) :
    0.013 < deltaQuarter P :=
  deltaQuarter_gt hP (admissible_nonempty P)

end
end GP.Variation
