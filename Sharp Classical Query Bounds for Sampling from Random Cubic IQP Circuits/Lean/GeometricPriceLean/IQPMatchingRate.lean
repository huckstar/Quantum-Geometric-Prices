import GeometricPriceLean.IQPListRate

/-!
# Matching threshold for the list of tests

Six powers of 7/8 give a strict improvement over 1/2. This slack absorbs
the fourth power of h in the bias budget, including integer rounding.
-/

namespace GP.ListRate
noncomputable section
open Real Filter

def k (m : ℕ) := ⌈6 * h m⌉₊

theorem k_pos : ∀ᶠ m : ℕ in atTop, 1 ≤ k m := by
  filter_upwards [h_grows.eventually (eventually_gt_atTop 0)] with m hh
  exact Nat.ceil_pos.mpr (by positivity : 0 < 6 * h m)

theorem bias_le_B : ∀ᶠ m : ℕ in atTop, (7/8:ℝ) ^ k m ≤ B m := by
  let A := -(6 * log (7/8) + log 2)
  have hA : 0 < A := by
    have hn := Real.log_neg (by norm_num : (0:ℝ) < (7/8)^6 * 2) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hn
    push_cast at hn
    exact neg_pos.mpr hn
  filter_upwards [h_grows.eventually (eventually_gt_atTop 0),
    log_grows.eventually (eventually_gt_atTop 0),
    h_grows.eventually ((Real.isLittleO_log_id_atTop.const_mul_left (4:ℝ)).def hA),
    B_pos] with m hh hm hs hb
  change ‖4 * log (h m)‖ ≤ A * ‖h m‖ at hs
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hh.le] at hs
  have hx := (le_abs_self _).trans hs
  unfold A at hx
  have hlog : log (log (m:ℝ)) = h m * log 2 := by
    rw [h, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have hround : 6 * h m ≤ (k m : ℝ) := Nat.le_ceil _
  have hk := mul_le_mul_of_nonpos_right hround
    (Real.log_neg (by norm_num : (0:ℝ)<7/8) (by norm_num)).le
  apply (Real.log_le_log_iff (by positivity) hb).mp
  rw [Real.log_pow, B, one_div, Real.log_inv, Real.log_mul hm.ne' (pow_ne_zero _ hh.ne'),
    Real.log_pow, hlog]
  push_cast
  linarith only [hx, hk]

theorem B_small : ∀ᶠ m : ℕ in atTop, B m ≤ 1/100 := by
  filter_upwards [log_grows.eventually (eventually_ge_atTop 100),
    h_grows.eventually (eventually_ge_atTop 1)] with m hm hh
  exact one_div_le_one_div_of_le (by norm_num)
    (hm.trans (le_mul_of_one_le_right (by linarith only [hm]) (one_le_pow₀ hh)))

theorem k_width : ∀ᶠ m : ℕ in atTop, ((3*k m : ℕ):ℝ) ≤ 19 * h m := by
  filter_upwards [h_grows.eventually (eventually_ge_atTop 3)] with m hh
  have hc : (k m:ℝ) < 6*h m + 1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  linarith only [hc, hh]

theorem k_exponent : ∀ᶠ m : ℕ in atTop, ((3*k m : ℕ):ℝ) ≤ 400 * h m ^ 3 := by
  filter_upwards [k_width, h_grows.eventually (eventually_ge_atTop 1)] with m hw hh
  have hp := pow_le_pow_right₀ hh (by decide : 1 ≤ (3:ℕ))
  rw [pow_one] at hp
  linarith only [hw, hh, hp]

theorem k_le_D : ∀ᶠ m : ℕ in atTop, (2:ℝ)^(3*k m) ≤ D 400 m := by
  filter_upwards [k_exponent] with m he
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans he

theorem k_le_count : ∀ᶠ m : ℕ in atTop, (m:ℝ)^(3*k m) ≤ count 400 m := by
  filter_upwards [k_exponent, eventually_ge_atTop 1,
    log_grows.eventually (eventually_ge_atTop 0)] with m he hm hp
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  exact mul_le_mul_of_nonneg_right he hp

theorem k_cost : ∀ᶠ m : ℕ in atTop,
    ((3*k m*(m^2) : ℕ) : ℝ) ≤ 19*(m:ℝ)^2*h m := by
  filter_upwards [k_width] with m hw
  rw [Nat.cast_mul, Nat.cast_pow, mul_right_comm (19:ℝ)]
  exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)

theorem matching_rates : ∀ᶠ m : ℕ in atTop,
    1 ≤ k m ∧ (7/8:ℝ)^(k m) ≤ B m ∧ B m ≤ 1/100 ∧
    (2:ℝ)^(3*k m) ≤ D 400 m ∧ (m:ℝ)^(3*k m) ≤ count 400 m ∧
    ((3*k m*(m^2) : ℕ) : ℝ) ≤ 19*(m:ℝ)^2*h m :=
  k_pos.and (bias_le_B.and (B_small.and (k_le_D.and (k_le_count.and k_cost))))

end
end GP.ListRate
