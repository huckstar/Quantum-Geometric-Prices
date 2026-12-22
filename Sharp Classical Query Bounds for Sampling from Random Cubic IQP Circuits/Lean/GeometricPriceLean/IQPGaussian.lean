import GeometricPriceLean.IQPWick
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Real Gaussian moments and Wick's recurrence

All powers are integrable. Integration by parts against the density
yields the two-step moment recurrence at positive variance. The degenerate
case is handled directly as a point mass.
-/

namespace GP.Gaussian
open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem density_power {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 v x * x^n) := by
  have hpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hv)
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (2 * (v : ℝ))⁻¹)
    (s := n) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp_rw [Real.rpow_natCast] at h
  convert h.const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ using 1
  funext x
  rw [gaussianPDFReal, sub_zero, div_eq_inv_mul, mul_neg, neg_mul]
  ring

/-- Integrability for every power, including a point mass at variance zero. -/
theorem integrable_pow (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x^n) (gaussianReal 0 v) := by
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var]
    exact integrable_dirac
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 v) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
    using density_power hv n

private theorem weighted_density_derivative {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => -(v : ℝ) * gaussianPDFReal 0 v t)
      (gaussianPDFReal 0 v x * x) x := by
  have hne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hd := ((((hasDerivAt_id' x).pow 2).neg.div_const (2 * (v : ℝ))).exp.const_mul
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹).const_mul (-(v : ℝ))
  simp only [gaussianPDFReal, sub_zero]
  convert hd using 1
  norm_num
  field_simp
  ring

private theorem centered {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, x^1 ∂gaussianReal 0 v) = 0 := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  have h := integral_neg_eq_self (fun x => gaussianPDFReal 0 v x * x) volume
  have hs (x : ℝ) : gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
    simp only [gaussianPDFReal, sub_zero, neg_sq]
  simp only [hs, mul_neg, integral_neg] at h
  simp only [smul_eq_mul, pow_one]
  linarith only [h]


/-- The density derivative converts x^(n+2) to the Gaussian moment of
order n after one integration by parts on the whole line. -/
theorem moment_step {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    (∫ x : ℝ, x^(n+2) ∂gaussianReal 0 v) =
      ((n : ℝ)+1) * (v : ℝ) * (∫ x : ℝ, x^n ∂gaussianReal 0 v) := by
  let g := gaussianPDFReal 0 v
  let a := ((n : ℝ) + 1)
  have hu (x : ℝ) : HasDerivAt (fun t => t^(n+1)) (a*x^n) x := by
    simpa [a] using (hasDerivAt_id' x).pow (n+1)
  have hab (x : ℝ) : x^(n+1) * (g x * x) = g x * x^(n+2) := by ring
  have hba (x : ℝ) : a*x^n * (-(v : ℝ) * g x) = -(a * (v : ℝ)) * (g x * x^n) := by ring
  have h0 (x : ℝ) : x^(n+1) * (-(v : ℝ) * g x) = -(v : ℝ) * (g x * x^(n+1)) := by ring
  have ih1 : Integrable (fun x => x^(n+1) * (g x * x)) := by
    simp_rw [hab]; exact density_power hv (n+2)
  have ih2 : Integrable (fun x => a*x^n * (-(v : ℝ) * g x)) := by
    simp_rw [hba]; exact (density_power hv n).const_mul _
  have ih3 : Integrable (fun x => x^(n+1) * (-(v : ℝ) * g x)) := by
    simp_rw [h0]; exact (density_power hv (n+1)).const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => x^(n+1)) (u' := fun x => a*x^n)
    (v := fun x => -(v : ℝ) * g x) (v' := fun x => g x * x)
    hu (weighted_density_derivative hv) ih1 ih2 ih3
  simp only [hab, hba] at h
  rw [integral_const_mul, neg_mul, neg_neg] at h
  simp only [integral_gaussianReal_eq_integral_smul hv, smul_eq_mul]
  exact h

/-- The recursive number in the Wick-counting proof is exactly the
ordinary nth moment of the Gaussian probability measure. -/
theorem moment (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x^n ∂gaussianReal 0 v) = GP.Wick.gaussian v n := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var, integral_dirac]
    match n with
    | 0 => simp [Wick.gaussian]
    | 1 => simp [Wick.gaussian]
    | k+2 => simp [Wick.gaussian]
  · induction n using Nat.twoStepInduction with
    | zero => simp [Wick.gaussian]
    | one => exact centered hv
    | more n h _ => rw [moment_step hv, h, Wick.gaussian]

end GP.Gaussian
