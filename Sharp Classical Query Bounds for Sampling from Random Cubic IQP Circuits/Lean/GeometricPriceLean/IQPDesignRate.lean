import GeometricPriceLean.IQPListTail
import GeometricPriceLean.IQPListRate
import GeometricPriceLean.IQPThreshold

/-! Short lists at the sharp scale. For fixed positive error and
Lipschitz constant, a constant increase of b over H suffices. -/
noncomputable section
namespace GP.Design
open GP.ListRate GP.Comparison GP.ListTest Real Filter

theorem support_estimate {m n : ℕ} {K : ℝ}
    (hk : 0 < K) (hh : 1 ≤ h m) (hs : (n:ℝ) ≤ K*h m) :
    (2:ℝ)^n ≤ D K m := by
  have h3 := pow_le_pow_right₀ hh (by decide : 1 ≤ (3:ℕ))
  rw [pow_one] at h3
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_pow, Real.log_exp]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans
    (hs.trans (mul_le_mul_of_nonneg_left h3 hk.le))

theorem exponent {K A : ℝ} (hk : 0 < K) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, Threshold.H m + C ≤ (b:ℝ) →
      K*h m*log (m:ℝ) + (-A / (1/(2:ℝ)^b)) ≤ -log (m:ℝ) := by
  let C := max 0 (Real.logb 2 ((K+1)/A))
  have hc : 0 ≤ C := le_max_left _ _
  have hc' : K+1 ≤ A * (2:ℝ)^C := by
    rw [mul_comm,← div_le_iff₀ hA,← Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    exact le_max_right _ _
  refine ⟨C,hc,?_⟩
  filter_upwards [h_grows.eventually (eventually_ge_atTop 1),
    log_grows.eventually (eventually_gt_atTop 0)] with m hh hm
  intro b hb
  have hh' : 0 < h m := zero_lt_one.trans_le hh
  have hpow : log (m:ℝ) * h m * (2:ℝ)^C ≤ (2:ℝ)^b := by
    rw [← Real.rpow_natCast]
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb)
    rw [Threshold.H, Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_logb (by norm_num) (by norm_num) (show 0 < Threshold.h m from hh')]
    change _ ≤ (2:ℝ) ^ (Real.logb 2 (log (m:ℝ))) * h m * (2:ℝ)^C
    rw [Real.rpow_logb (by norm_num) (by norm_num) hm]
  rw [div_div_eq_mul_div, div_one]
  linarith only [mul_le_mul_of_nonneg_right hc' (mul_nonneg hm.le hh'.le),
    mul_le_mul_of_nonneg_left hpow hA.le, mul_le_mul_of_nonneg_left hh hm.le]

theorem decay_short {K L η δ : ℝ} (hk : 0 < K) (hL : 0 < L)
    (hη : 0 < η) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, Threshold.H m + C ≤ (b:ℝ) →
      exp (K*h m*log (m:ℝ)) * cost (size m) (1/(2:ℝ)^b) L η ≤ δ := by
  let A := 2*((η/2)/2)^2 / (Real.pi^2 * L^2)
  have hA : 0 < A := by unfold A; positivity
  have hz := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp log_grows)).const_mul 3
  rw [mul_zero] at hz
  obtain ⟨C,hc,h1⟩ := exponent hk hA
  refine ⟨C,hc,?_⟩
  filter_upwards [h1, second_exponent K, hz.eventually (gt_mem_nhds hδ),
    h_grows.eventually (eventually_ge_atTop 1),
    log_grows.eventually (eventually_ge_atTop 0)] with m hm h2 hz' hh hℓ
  intro b hb
  have h3 := pow_le_pow_right₀ hh (by decide : 1 ≤ (3:ℕ))
  rw [pow_one] at h3
  have h2' : K * h m * log (m:ℝ) + -size m ≤ -log (m:ℝ) :=
    le_trans (by gcongr) h2
  have he : -(2*((η/2)/2)^2)/(Real.pi^2*((1/(2:ℝ)^b)*L^2)) = -A / (1/(2:ℝ)^b) := by
    unfold A
    rw [← neg_div, div_div]
    ring
  refine le_trans ?_ (le_of_lt hz')
  change _ ≤ 3 * exp (-log (m:ℝ))
  rw [cost, he, mul_add, mul_left_comm _ (2:ℝ), ← Real.exp_add, ← Real.exp_add]
  linarith only [Real.exp_le_exp.mpr (hm b hb), Real.exp_le_exp.mpr h2']

end GP.Design
