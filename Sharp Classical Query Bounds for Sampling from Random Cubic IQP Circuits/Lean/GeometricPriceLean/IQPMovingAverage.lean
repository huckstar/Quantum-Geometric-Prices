import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Uniform C¹ approximation with the same Lipschitz constant -/

noncomputable section
namespace GP.Pisier
open MeasureTheory


/-- A moving average of width δ/L is uniformly within δ of f. Its derivative
is the associated difference quotient, so it still has absolute value at most L. -/
theorem approximate {f : ℝ → ℝ} {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    ∃ g d : ℝ → ℝ, Continuous g ∧ Continuous d ∧
      (∀ x, HasDerivAt g (d x) x) ∧ (∀ x, |d x| ≤ L) ∧ (∀ x, |g x - f x| ≤ δ) := by
  have hlip : LipschitzWith ⟨L, hL.le⟩ f := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    simpa only [Real.dist_eq] using hf
  have hc := hlip.continuous
  let w := δ / L
  have hw : 0 < w := div_pos hδ hL
  let F (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  let g (x : ℝ) := (F (x + w) - F x) / w
  let d (x : ℝ) := (f (x + w) - f x) / w
  have hd (x : ℝ) : HasDerivAt g (d x) x := by
    have h := (hF (x + w)).comp x ((hasDerivAt_id' x).add_const w)
    rw [mul_one] at h
    exact (h.sub (hF x)).div_const w
  refine ⟨g, d, continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt),
    by unfold d; fun_prop, hd, ?_, ?_⟩
  · intro x
    unfold d
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    simpa only [add_sub_cancel_left, abs_of_pos hw] using hf (x + w) x
  intro x
  have hdiff (t : ℝ) (ht : t ∈ Set.uIoc x (x + w)) : ‖f t - f x‖ ≤ δ := by
    rw [Set.uIoc_of_le (by linarith)] at ht
    rw [Real.norm_eq_abs]
    refine (hf t x).trans ?_
    rw [abs_of_pos (sub_pos.mpr ht.1)]
    calc
      _ ≤ L * w := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL.le
      _ = δ := mul_div_cancel₀ δ hL.ne'
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => f t - f x) hdiff
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left,
    smul_eq_mul, abs_of_pos hw] at h
  unfold g F
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), div_sub' hw.ne', abs_div, abs_of_pos hw,
    div_le_iff₀ hw]
  exact h

end GP.Pisier
