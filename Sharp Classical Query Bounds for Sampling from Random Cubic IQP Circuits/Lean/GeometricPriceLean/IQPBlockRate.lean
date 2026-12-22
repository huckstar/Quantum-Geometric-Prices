import GeometricPriceLean.IQPListRate
import GeometricPriceLean.IQPThreshold

/-! At the constructive endpoint, the collision exponent of all masks
fits below k log u by using a fixed offset from h + log₂ h. -/
noncomputable section
namespace GP.Block
open GP.Comparison Real Filter

theorem power_scale {k m : ℕ} {C : ℝ}
    (hm : 0 < log (m : ℝ)) (hh : 0 < Threshold.h m)
    (hk : (k:ℝ) ≤ Threshold.H m - C) :
    (2:ℝ)^k * (2:ℝ)^C ≤ log (m:ℝ) * Threshold.h m := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (le_sub_iff_add_le.mp hk)).trans_eq ?_
  rw [Threshold.H,Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_logb (by norm_num) (by norm_num) hh]
  congr 1
  exact Real.rpow_logb (by norm_num) (by norm_num) hm

theorem fit {k m : ℕ} (hu : 2 ≤ size m) (hk : (k:ℝ) ≤ size m) :
    k * ⌈size m ^ 3⌉₊ ≤ m := by
  have hs : 1 ≤ size m := by linarith
  have hd : (⌈size m ^ 3⌉₊:ℝ) ≤ (size m)^4 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ size m ^ 3)
    have hl := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ size m ^ 3)
    rw [show size m ^ 4 = size m ^ 3 * size m by ring]
    linarith only [hh, hl, one_le_pow₀ hs (n:=3)]
  have he : size m ^ 100 = m := by rw [size_power]; norm_num
  have h : (k:ℝ) * ⌈size m ^ 3⌉₊ ≤ (m:ℝ) := by
    refine le_trans (mul_le_mul hk hd (by positivity) (by positivity)) ?_
    rw [← pow_succ', ← he]
    exact pow_le_pow_right₀ hs (by decide)
  exact_mod_cast h

theorem rate (A : ℝ) (ha : 1 ≤ A) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop,
      let k := ⌊Threshold.H m - C⌋₊
      let u := Comparison.size m
      let d := ⌈u^3⌉₊
      0 < k ∧ 0 < d ∧ k*d ≤ m ∧ (k:ℝ) ≤ u ∧ (2:ℝ)^k * 2 ≤ u ∧
        (2:ℝ)^k * Real.log A ≤ (k:ℝ)*Real.log u := by
  have hla := log_nonneg ha
  let C₀ := Real.logb 2 (200 * log A + 1)
  have hc₀ : 0 ≤ C₀ := Real.logb_nonneg (by norm_num) (by linarith)
  refine ⟨C₀,hc₀,?_⟩
  intro C hC
  have hcp := hc₀.trans hC
  have hc : 200 * log A ≤ (2:ℝ)^C :=
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
      ((Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hC)
  filter_upwards [size_grows.eventually_ge_atTop 2,
    Threshold.h_tendsto.eventually_ge_atTop 16, Threshold.h_tendsto.eventually_ge_atTop (2*C+2),
    ListRate.log_grows.eventually (eventually_gt_atTop 0),
    ListRate.D_le_size 3,eventually_ge_atTop 1] with m hu hh hc' hm hD hm'
  let k := ⌊Threshold.H m - C⌋₊
  obtain ⟨hl,hl',_⟩ := Threshold.log_correction hh
  have hp : 0 < Threshold.h m := by linarith
  have hkc : (k:ℝ) ≤ Threshold.H m - C := Nat.floor_le (by unfold Threshold.H; linarith)
  have hlo : Threshold.h m ≤ 2 * (k:ℝ) := by
    have hf : Threshold.H m - C < (k:ℝ) + 1 := Nat.lt_floor_add_one _
    unfold Threshold.H at hf
    linarith only [hf, hl, hc']
  have hbound : (2:ℝ)^k * 2 ≤ size m := by
    rw [← pow_succ]
    refine le_trans ?_ hD
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_pow,Real.log_exp]
    refine le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])) ?_
    have h3 := pow_le_pow_right₀ (by linarith : 1 ≤ Threshold.h m) (by decide : 1 ≤ (3:ℕ))
    rw [pow_one] at h3
    change _ ≤ 3 * Threshold.h m ^ 3
    unfold Threshold.H at hkc
    push_cast
    linarith only [hkc, hl', h3, hcp, hh]
  have hku : (k:ℝ) ≤ size m := by
    have hkn : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
    linarith
  have hk : 0 < k := Nat.cast_pos.mp (by linarith : 0 < (k:ℝ))
  refine ⟨hk,Nat.ceil_pos.mpr (by positivity),fit hu hku,hku,hbound,?_⟩
  have hlog : log (size m) = log (m:ℝ) / 100 := by
    have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm'
    rw [size, log_rpow hmp]
    ring
  change (2:ℝ)^k * log A ≤ (k:ℝ)*log (size m)
  rw [hlog]
  linarith only [power_scale hm hp hkc,
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2^k),
    mul_le_mul_of_nonneg_left hlo hm.le]

end GP.Block
