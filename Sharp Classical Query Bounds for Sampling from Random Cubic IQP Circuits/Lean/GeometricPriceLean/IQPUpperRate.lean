import GeometricPriceLean.IQPUpperCount
import GeometricPriceLean.IQPSharpTest

/-! Rounding the sharp obstruction. The polynomial number of extra
edges in the dense family is absorbed by a constant increase in block
size. The cost of encoding the subset of triples is absorbed separately. -/
noncomputable section
namespace GP.Upper
open GP.ListRate GP.Threshold Filter
open scoped Classical

def width (c : ℝ) (m : ℕ) := ⌈H m + c⌉₊

theorem width_rate {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ m : ℕ in atTop, ListRate.h m ≤ (width c m : ℝ) ∧
      (width c m : ℝ) ≤ 3*ListRate.h m := by
  filter_upwards [h_tendsto.eventually_ge_atTop 16, h_tendsto.eventually_ge_atTop (c+1)]
    with m hm ht
  obtain ⟨h0,h1,_⟩ := log_correction hm
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ H m + c by unfold H; linarith)
  have hlo := Nat.le_ceil (H m + c)
  unfold H at hhi hlo
  change Threshold.h m ≤ (width c m : ℝ) ∧ (width c m : ℝ) ≤ 3*Threshold.h m
  unfold width H
  constructor <;> linarith

theorem width_tendsto {c : ℝ} (hc : 0 ≤ c) : Tendsto (width c) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [width_rate hc, h_grows.eventually_ge_atTop (n:ℝ)] with m hw hh
  exact_mod_cast hh.trans hw.1

theorem absorb (b D : ℕ) :
    b.choose 3 + D*b^2 ≤ (b + 6*D + 2).choose 3 := by
  have h : ((b:ℝ)+6*D)^3/6 ≤ ((b+6*D+2).choose 3 : ℝ) :=
    (block_volume (by positivity) (by push_cast; linarith) le_rfl).1
  have hb : (b.choose 3:ℝ) ≤ (b:ℝ)^3/6 := by
    rw [cast_choose_three]
    by_cases h1 : b = 0
    · simp [h1]
    have h2 : (1:ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
    linarith only [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ b by positivity),
      (show (0:ℝ) ≤ b by positivity)]
  have h' : (b.choose 3:ℝ) + (D:ℝ)*b^2 ≤ ((b+6*D+2).choose 3 : ℝ) := by
    linarith only [hb,h, show (0:ℝ) ≤ (D:ℝ)*b^2 by positivity,
      show (0:ℝ) ≤ (D:ℝ)^2*b by positivity, show (0:ℝ) ≤ (D:ℝ)^3 by positivity]
  exact_mod_cast h'

theorem absorb_width {c C : ℝ} (hc : 0 ≤ c) {D : ℕ}
    (hC : c+6*D+3 ≤ C) :
    ∀ᶠ m : ℕ in atTop, (width c m).choose 3 + D*(width c m)^2 ≤
      upper (Threshold.h m) C := by
  filter_upwards [h_tendsto.eventually_ge_atTop 16] with m hm
  obtain ⟨h0,_,_⟩ := log_correction hm
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ H m + c by unfold H; linarith)
  have hlo := Nat.le_ceil (H m + C)
  refine (absorb (width c m) D).trans (Nat.choose_le_choose 3 ?_)
  change ⌈H m + c⌉₊ + 6*D + 2 ≤ ⌈H m+C⌉₊
  exact_mod_cast (show (⌈H m + c⌉₊ : ℝ) + 6*D + 2 ≤ (⌈H m+C⌉₊:ℝ) by linarith)

def scale (K : ℕ) : ℝ := 3*K + 1

theorem list_rate {c : ℝ} (hc : 0 ≤ c) (K : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((K * width c m : ℕ) : ℝ) ≤ scale K * ListRate.h m ∧
      (Fintype.card (Reach m (K * width c m)) : ℝ) ≤
        Real.exp (scale K * ListRate.h m * Real.log m) := by
  filter_upwards [width_rate hc, h_grows.eventually_ge_atTop 1,
    row_exponent ((3*(K:ℝ))^3), log_grows.eventually_ge_atTop 0,
    eventually_ge_atTop 1] with m hw hh hrow hlog hm
  let n := K * width c m
  have hn : (n:ℝ) ≤ 3*K*ListRate.h m := by
    unfold n
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have hn3 := pow_le_pow_left₀ (show 0 ≤ (n:ℝ) by positivity) hn 3
  rw [mul_pow] at hn3
  constructor
  · unfold scale
    change (n:ℝ) ≤ _
    linarith only [hn,hh]
  have hcard : (Fintype.card (Reach m n) : ℝ) ≤ (m:ℝ)^n * (2:ℝ)^(n^3) := by
    exact_mod_cast count_reach (k:=n) hm
  refine hcard.trans ?_
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast
  unfold scale
  have hb : (n:ℝ)^3 * Real.log 2 ≤ (n:ℝ)^3 :=
    mul_le_of_le_one_right (by positivity)
      (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  linarith only [hb,hn3,hrow,hlog,mul_le_mul_of_nonneg_right hn hlog,
    mul_le_mul_of_nonneg_right hh hlog]

end GP.Upper
