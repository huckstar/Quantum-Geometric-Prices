import GeometricPriceLean.IQPStripLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The two-point normal approximation for the noisy sign pair
via its exact characteristic function. -/

noncomputable section
namespace GP.Covariance
open Real Filter
open scoped Topology

theorem cos_limit (a : ℝ) : Tendsto
    (fun n : ℕ => (n : ℝ) * (cos (a / √n) - 1)) atTop (𝓝 (-(a^2)/2)) := by
  by_cases ha : a = 0
  · subst a
    simp
  have hs : Tendsto (fun n : ℕ => √n) atTop atTop := by
    simp only [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => a/√n/2) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ((tendsto_const_nhds (x := a)).div_atTop hs).div_const 2,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero (div_ne_zero ha (by positivity)) (by norm_num)
  have hz := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)).comp h
  simp only [Function.comp_def, zero_add, sin_zero, sub_zero, smul_eq_mul, cos_zero] at hz
  have hi := (hz.pow 2).const_mul (-(a^2)/2)
  simp only [one_pow, mul_one] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have he : cos (a/√n) - 1 = -2 * sin (a/√n/2)^2 := by
    linarith only [show cos (a/√n) = 2 * cos (a/√n/2)^2 - 1 by
      rw [← Real.cos_two_mul, show 2 * (a / √n / 2) = a / √n by ring],
      Real.sin_sq_add_cos_sq (a/√n/2)]
  rw [he]
  simp only [mul_pow, inv_pow, div_pow, sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

theorem powers_limit (x : ℕ → ℝ) (a : ℝ)
    (h : Tendsto (fun n : ℕ => n * (x n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n => x n ^ n) atTop (𝓝 (exp a)) := by
  have hp : ∀ᶠ n in atTop, 0 ≤ x n := by
    filter_upwards [h.eventually (lt_mem_nhds (show a-1<a by linarith)),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1-a)),
      eventually_gt_atTop 0] with n hx hn hn'
    exact nonneg_of_mul_nonneg_left (show 0 ≤ x n * (n:ℝ) by nlinarith) (show (0:ℝ) < n by positivity)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := ((show Tendsto exp (𝓝[<] a) (𝓝 (exp a)) from
      continuous_exp.continuousWithinAt).eventually (lt_mem_nhds hb) |>.and
      self_mem_nhdsWithin).exists
    change c < a at hc'
    filter_upwards [h.eventually (lt_mem_nhds hc'), eventually_gt_atTop 0,
      (tendsto_one_plus_div_pow_exp c).eventually (lt_mem_nhds hc),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-c))] with n hx hn hb' hn'
    have hn'': (0:ℝ) < n := by positivity
    refine hb'.trans_le (pow_le_pow_left₀ ?_ ?_ n)
    · rw [← neg_le_iff_add_nonneg', le_div_iff₀ hn'']
      linarith
    · rw [← le_sub_iff_add_le', div_le_iff₀ hn'']
      linarith
  · intro b hb
    obtain ⟨c,hc,hc'⟩ := ((show Tendsto exp (𝓝[>] a) (𝓝 (exp a)) from
      continuous_exp.continuousWithinAt).eventually (gt_mem_nhds hb) |>.and
      self_mem_nhdsWithin).exists
    change a < c at hc'
    filter_upwards [h.eventually (gt_mem_nhds hc'), eventually_gt_atTop 0, hp,
      (tendsto_one_plus_div_pow_exp c).eventually (gt_mem_nhds hc)] with n hx hn hp' hb'
    refine lt_of_le_of_lt (pow_le_pow_left₀ hp' ?_ n) hb'
    rw [← sub_le_iff_le_add', le_div_iff₀ (show (0:ℝ) < n by positivity)]
    linarith


theorem transform_limit (ρ a b : ℝ) : Tendsto
    (fun n : ℕ => (((1+ρ)/2 * cos ((a+b)/√n) + (1-ρ)/2 * cos ((a-b)/√n))^n))
    atTop (𝓝 (exp (-(a^2+b^2+2*a*b*ρ)/2))) := by
  apply powers_limit
  have he := ((cos_limit (a+b)).const_mul ((1+ρ)/2)).add
    ((cos_limit (a-b)).const_mul ((1-ρ)/2))
  convert he using 1
  · funext n; ring
  · congr 2; ring

end GP.Covariance
