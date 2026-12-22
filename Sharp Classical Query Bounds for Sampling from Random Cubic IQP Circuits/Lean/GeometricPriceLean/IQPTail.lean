import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Clipping an unnormalized Gaussian integral

For t ≥ 9 the density is bounded above by (t/9) times itself. The latter
function has an elementary primitive. The estimate below is uniform in the
endpoint, and all rational comparisons use exact arithmetic.
-/

namespace GP.Tail

open MeasureTheory Set Real

noncomputable section

/-- Signed integral from zero, before division by the Gaussian normalizer. -/
def primitive (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.exp (-(t^2) / 2)

theorem primitive_neg (x : ℝ) : primitive (-x) = -primitive x := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun t => Real.exp (-(t^2) / 2))
  simp only [neg_sq, neg_zero] at h
  unfold primitive
  rw [h, intervalIntegral.integral_symm (0 : ℝ) (-x), neg_neg]

theorem majorant_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.exp (-(t^2) / 2) / 9)
      (x / 9 * Real.exp (-(x^2) / 2)) x := by
  have h := (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).neg.div_const 9)
  convert h using 1
  norm_num
  ring

/-- For every finite endpoint past 9, the omitted area is at most exp(-81/2)/9. -/
theorem tail_integral {x : ℝ} (hx : 9 ≤ x) :
    |primitive x - primitive 9| ≤ Real.exp (-(9^2) / 2) / 9 := by
  let f := fun t : ℝ => Real.exp (-(t^2) / 2)
  let g := fun t : ℝ => t / 9 * f t
  have ht : Continuous (fun t : ℝ => t) := continuous_id
  have hf : Continuous f := Real.continuous_exp.comp ((ht.pow 2).neg.div_const 2)
  have hg : Continuous g := (continuous_id.div_const 9).mul hf
  have hsplit : primitive x - primitive 9 = ∫ t in (9 : ℝ)..x, f t := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 9) (hf.intervalIntegrable 9 x)
    unfold primitive
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact h.symm)
  have hpos : 0 ≤ ∫ t in (9 : ℝ)..x, f t :=
    intervalIntegral.integral_nonneg hx fun _ _ => (Real.exp_pos _).le
  rw [hsplit, abs_of_nonneg hpos]
  calc
    _ ≤ ∫ t in (9 : ℝ)..x, g t := by
      apply intervalIntegral.integral_mono_on hx (hf.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro t ht
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [ht.1] : 1 ≤ t / 9)
    _ = -f x / 9 - -f 9 / 9 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -f t / 9) (fun t _ => majorant_deriv t)
        (hg.intervalIntegrable _ _)
    _ ≤ _ := by
      change -f x / 9 - -f 9 / 9 ≤ f 9 / 9
      linarith [show 0 < f x from Real.exp_pos _]

/-- The tangent inequality gives exp(81/2) ≥ (7/6)^243. -/
theorem tail_numerical : Real.exp (-(9^2) / 2) / 9 ≤ 1 / (10 : ℝ)^17 := by
  have hexp : 7 / 6 ≤ Real.exp (1 / 6) := by linarith [Real.add_one_le_exp (1 / 6)]
  have hexp' : (10 : ℝ)^17 / 9 ≤ Real.exp ((9 : ℝ)^2 / 2) := by
    calc
      _ ≤ ((7 : ℝ) / 6)^243 := by norm_num
      _ ≤ Real.exp (1 / 6)^243 := pow_le_pow_left₀ (by norm_num) hexp _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [neg_div, Real.exp_neg, ← one_div]
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10^17 / 9) hexp'
  linarith

theorem clipped_upper (x : ℝ) :
    |primitive x - primitive (min x 9)| ≤ 1 / (10 : ℝ)^17 := by
  rcases le_total x 9 with h | h
  · rw [min_eq_left h, sub_self, abs_zero]
    norm_num
  · rw [min_eq_right h]
    exact (tail_integral h).trans tail_numerical

/-- Signed clipping works for arbitrary real arguments, including negative endpoints. -/
theorem primitive_clip (x : ℝ) :
    |primitive x - primitive (min |x| 9) * (if x < 0 then -1 else 1)| ≤
      1 / (10 : ℝ)^17 := by
  by_cases h : x < 0
  · rw [if_pos h, abs_of_neg h, mul_neg_one]
    have ht := clipped_upper (-x)
    rw [primitive_neg, ← neg_add', abs_neg] at ht
    simpa only [sub_neg_eq_add] using ht
  · have hn := le_of_not_gt h
    rw [if_neg h, abs_of_nonneg hn, mul_one]
    exact clipped_upper x

end
end GP.Tail
