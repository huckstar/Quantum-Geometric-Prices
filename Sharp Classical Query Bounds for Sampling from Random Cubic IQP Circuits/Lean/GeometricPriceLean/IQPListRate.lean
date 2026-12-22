import GeometricPriceLean.IQPComparison

/-!
# Growth estimates for the list of tests

The factor h is the base-two logarithm of the natural logarithm of the
dimension. Both errors in the union bound are eventually bounded by 1/m
after charging the full list, up to the factor two in the first tail.
-/

namespace GP.ListRate
noncomputable section
open Real Filter GP.Comparison

def h (m : ℕ) := log (log (m : ℝ)) / log 2
def B (m : ℕ) := 1 / (log (m : ℝ) * h m ^ 4)
def D (C : ℝ) (m : ℕ) := exp (C * h m ^ 3)
def count (C : ℝ) (m : ℕ) := exp (C * h m ^ 3 * log (m : ℝ))

theorem log_grows : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem h_grows : Tendsto h atTop atTop :=
  (Real.tendsto_log_atTop.comp log_grows).atTop_div_const (Real.log_pos (by norm_num))

theorem B_pos : ∀ᶠ m : ℕ in atTop, 0 < B m := by
  filter_upwards [log_grows.eventually (eventually_gt_atTop 0),
    h_grows.eventually (eventually_gt_atTop 0)] with m hm hh
  unfold B
  exact one_div_pos.mpr (mul_pos hm (pow_pos hh _))

/-- The logarithm of the row count fits in one quarter of log(size m). -/
theorem row_exponent (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C * h m ^ 3 ≤ log (m : ℝ) / 400 := by
  have hl := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1)).const_mul_left (C / (log 2)^3)
  filter_upwards [log_grows.eventually (hl.def (by norm_num : (0:ℝ)<1/400)),
    log_grows.eventually (eventually_ge_atTop 0)] with m hm hp
  change ‖C / (log 2)^3 * log (log (m:ℝ)) ^ ((3:ℕ):ℝ)‖ ≤
    1 / 400 * ‖log (m:ℝ) ^ (1:ℝ)‖ at hm
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs, Real.norm_of_nonneg hp] at hm
  unfold h
  rw [div_pow, ← mul_div_assoc, ← div_mul_eq_mul_div]
  linarith only [(le_abs_self _).trans hm]

theorem D_le_size (C : ℝ) : ∀ᶠ m : ℕ in atTop, D C m ≤ size m := by
  filter_upwards [row_exponent C, eventually_ge_atTop 1,
    log_grows.eventually (eventually_ge_atTop 0)] with m hC hm hp
  have hpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [D, size, rpow_def_of_pos hpos, exp_le_exp]
  linarith only [hC, hp]

theorem D_le_power (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, D C m ≤ (2:ℝ) ^ (size m ^ 10) := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [D_le_size C, size_grows.eventually (eventually_ge_atTop 1),
    size_grows.eventually (eventually_ge_atTop (1 / log 2))] with m hC hu ht
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 : 1 ≤ size m * log 2 := (div_le_iff₀ hl).mp ht
  have h2 : log 2 * (size m)^2 ≤ log 2 * (size m)^10 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide)) hl.le
  exact hC.trans (by linarith only [Real.add_one_le_exp (log 2 * size m ^ 10),
    h2, mul_le_mul_of_nonneg_left h1 (show 0 ≤ size m by linarith only [hu])])

theorem smoothing (C : ℝ) {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    ∀ᶠ m : ℕ in atTop, 4 * (2 * L * D C m) / √(size m) ≤ η / 2 := by
  filter_upwards [row_exponent C, eventually_ge_atTop 1,
    log_grows.eventually (eventually_ge_atTop (400 * (log (8*L) - log (η/2))))]
    with m hC hm hp
  have hpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [show 4 * (2 * L * D C m) = (8*L) * D C m by ring,
    ← Real.exp_log (by positivity : 0 < 8*L), D, ← Real.exp_add, size,
    sqrt_eq_rpow, ← Real.rpow_mul hpos.le, Real.rpow_def_of_pos hpos,
    ← Real.exp_sub, ← Real.exp_log (by positivity : 0 < η/2), Real.exp_le_exp]
  linarith only [hC, hp]

/-- After a union bound, an exponential with exponent −A/B still
decays at least as fast as 1/m, for every fixed A > 0. -/
theorem first_exponent (C : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ m : ℕ in atTop, C * h m ^ 3 * log (m:ℝ) + (-A / B m) ≤ -log (m:ℝ) := by
  filter_upwards [h_grows.eventually (eventually_ge_atTop 1),
    (h_grows.const_mul_atTop hA).eventually (eventually_ge_atTop (C+1)),
    log_grows.eventually (eventually_ge_atTop 0)] with m hh hC hm
  have h1 : C * h m ^ 3 + 1 ≤ A * h m ^ 4 := by
    linarith only [one_le_pow₀ hh (n := 3),
      mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ h m ^ 3)]
  rw [B, div_div_eq_mul_div, div_one]
  linarith only [mul_le_mul_of_nonneg_right h1 hm]

theorem second_exponent (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C * h m ^ 3 * log (m:ℝ) + -size m ≤ -log (m:ℝ) := by
  have hg := isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ) (by norm_num : (0:ℝ)<1/100)
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hg.eventuallyLE, row_exponent C,
    log_grows.eventually (eventually_ge_atTop 2)] with m hsize hC hm
  change ‖log (m:ℝ) ^ ((2:ℕ):ℝ)‖ ≤ ‖size m‖ at hsize
  rw [Real.rpow_natCast, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ size m by unfold size; positivity)] at hsize
  have h0 : 0 ≤ log (m:ℝ) := by linarith only [hm]
  linarith only [hsize, mul_le_mul_of_nonneg_right hC h0,
    mul_le_mul_of_nonneg_right hm h0, h0]

theorem decay (C : ℝ) {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    Tendsto (fun m : ℕ => count C m *
      (2*exp (-(2*((η/2)/2)^2)/(Real.pi^2*(B m*L^2))) + exp (-size m))) atTop (nhds 0) := by
  let A := 2*((η/2)/2)^2 / (Real.pi^2 * L^2)
  have hA : 0 < A := by unfold A; positivity
  have hz := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp log_grows)).const_mul 3
  rw [mul_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun m => by unfold count; positivity) ?_ hz
  filter_upwards [first_exponent C hA, second_exponent C] with m h1 h2
  change _ ≤ 3 * exp (-log (m:ℝ))
  have he : -(2*((η/2)/2)^2)/(Real.pi^2*(B m*L^2)) = -A / B m := by
    unfold A
    rw [← neg_div, div_div]
    ring
  rw [he, count, mul_add, mul_left_comm _ (2:ℝ), ← Real.exp_add, ← Real.exp_add]
  linarith only [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]

end
end GP.ListRate
