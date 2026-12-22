import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-!
# Normalization of the amplitude-biased Gaussian

Integrating by parts with u(x) = x and v(x) = exp(−x²/2) shows that
the second Gaussian moment equals the zeroth moment.
-/

namespace GP.Moment
open MeasureTheory

private theorem exponent (x : ℝ) : -(x^2)/2 = -(1/2) * x^2 := by ring

theorem integrable_density :
    Integrable (fun x : ℝ => x^2 * Real.exp (-(x^2)/2)) := by
  simp_rw [exponent]
  simpa only [Real.rpow_two] using
    integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := 2) (by norm_num) (by norm_num)

private theorem kernel_derivative (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(t^2)/2))
      (-(x * Real.exp (-(x^2)/2))) x := by
  convert ((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp using 1
  ring

theorem normalizing :
    (∫ x : ℝ, x^2 * Real.exp (-(x^2)/2)) = Real.sqrt (2 * Real.pi) := by
  let g (x : ℝ) := Real.exp (-(x^2)/2)
  have hg : Integrable g := by
    unfold g
    simp_rw [exponent]
    exact integrable_exp_neg_mul_sq (by norm_num)
  have hxg : Integrable (fun x : ℝ => x * g x) := by
    unfold g
    simp_rw [exponent]
    exact integrable_mul_exp_neg_mul_sq (by norm_num)
  have hxg' : Integrable (fun x : ℝ => x * (-(x * g x))) := by
    simp_rw [mul_neg, ← mul_assoc, ← sq]
    exact integrable_density.neg
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x) (u' := fun _ => 1)
    (v := g) (v' := fun x => -(x * g x))
    (fun x => hasDerivAt_id' x) kernel_derivative hxg' (by change Integrable (fun x => 1 * g x); simpa using hg) hxg
  simp only [mul_neg, ← mul_assoc, ← sq, integral_neg, neg_inj, one_mul] at h
  rw [h]
  unfold g
  simp_rw [exponent]
  rw [integral_gaussian]
  congr 1
  ring

end GP.Moment
