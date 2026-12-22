import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dimension of a common kernel

Starting at the explicit TV lower bound for a fixed sketch, a fixed
gain over uniform guessing forces the dimension of the kernel to grow
at most quadratically in m, independently of the number of layers.
-/

namespace GP.Fixed
open Filter Asymptotics
noncomputable section

def width (m : ℕ) : ℝ := 3 * (((m-1).choose 2 : ℕ) : ℝ)

def dimConstant (γ K : ℝ) : ℝ :=
  6 * |Real.log (γ / (2*K)) / Real.log (7 / 8)|

theorem width_pos {m : ℕ} (hm : 3 ≤ m) : 0 < width m := by
  exact mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem width_le (m : ℕ) : 2 * width m ≤ 6 * (m : ℝ) ^ 2 := by
  have h : (m-1).choose 2 ≤ m^2 :=
    (Nat.choose_le_choose _ (Nat.sub_le m 1)).trans (Nat.choose_le_pow m 2)
  have h' : (((m-1).choose 2 : ℕ) : ℝ) ≤ (m : ℝ)^2 := by exact_mod_cast h
  unfold width
  linarith

/-- K is the fixed positive prefactor of the exponential term.
The additive remainder need only be at most half the required gain. -/
theorem dimension_bound {m d : ℕ} {γ K τ err e : ℝ}
    (hm : 3 ≤ m) (hγ : 0 < γ) (hK : 0 < K) (herr : err ≤ γ / 2)
    (hgain : e ≤ τ - γ)
    (h1 : τ - K * (7 / 8 : ℝ) ^ ((d : ℝ) / (2 * width m)) - err ≤ e) :
    (d : ℝ) ≤ dimConstant γ K * (m : ℝ) ^ 2 := by
  let t := (d : ℝ) / (2 * width m)
  have ha : γ / (2*K) ≤ (7/8 : ℝ)^t := by
    rw [div_le_iff₀ (by positivity)]
    dsimp [t]
    linarith only [hgain, h1, herr]
  have hb := Real.log_le_log (by positivity) ha
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 7/8)] at hb
  have hneg := Real.log_neg (x := 7/8) (by norm_num) (by norm_num)
  have hc : t ≤ Real.log (γ / (2*K)) / Real.log (7 / 8) :=
    (le_div_iff_of_neg hneg).mpr hb
  have hw := width_pos hm
  have hd := (div_le_iff₀ (show 0 < 2 * width m by positivity)).mp (hc.trans (le_abs_self _))
  refine hd.trans ?_
  unfold dimConstant
  rw [mul_comm 6, mul_assoc]
  exact mul_le_mul_of_nonneg_left (width_le m) (abs_nonneg _)

/-- The o(1) term can be a signed sequence. The conclusion has real
Big-O semantics along all integer sizes, with no condition on small m. -/
theorem dimension_isBigO {d : ℕ → ℕ} {e err : ℕ → ℝ} {γ K τ : ℝ}
    (hγ : 0 < γ) (hK : 0 < K) (herr : Tendsto err atTop (nhds 0))
    (hgain : ∀ᶠ m in atTop, e m ≤ τ - γ)
    (h1 : ∀ᶠ m in atTop,
      τ - K * (7 / 8 : ℝ) ^ ((d m : ℝ) / (2 * width m)) - err m ≤ e m) :
    (fun m => (d m : ℝ)) =O[atTop] (fun m => (m : ℝ)^2) := by
  apply IsBigO.of_bound (dimConstant γ K)
  filter_upwards [eventually_ge_atTop 3, hgain, h1,
    herr.eventually (gt_mem_nhds (show 0 < γ / 2 by positivity))] with m hm hg hb hr
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (m : ℝ)),
    abs_of_nonneg (Nat.cast_nonneg (d m) : (0 : ℝ) ≤ d m)] using
    dimension_bound hm hγ hK (le_of_lt hr) hg hb

end
end GP.Fixed
