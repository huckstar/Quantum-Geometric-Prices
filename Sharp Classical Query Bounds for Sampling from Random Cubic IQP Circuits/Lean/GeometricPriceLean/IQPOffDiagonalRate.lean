import GeometricPriceLean.IQPOffDiagonal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Decay of the off-diagonal error

The four-slot counting overhead is polynomial in the row width. Its
square root times the inverse square root of the number of sites absorbs
every fixed real power of the row width.
-/
namespace GP.OffDiagonal
open Real Filter
open scoped Topology

/-- The overhead at order four contains eight powers of the dimension. -/
theorem overhead_four (m : ℕ) (hm : 1 ≤ m) :
    4 * ((Counting.overhead m 4 : ℝ) + 2) ≤ (4 * (2^56 + 2)) * (m : ℝ)^8 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ m+1)
    (show (m:ℝ)+1 ≤ 2*m by linarith only [hm']) 8
  have h2 := one_le_pow₀ hm' (n := 8)
  unfold Counting.overhead
  push_cast
  norm_num
  linarith only [h1, h2]

/-- Pointwise majorant after rounding a real exponent up to a natural. -/
theorem error_majorant (m : ℕ) (hm : 1 ≤ m) (C : ℝ) :
    (m:ℝ)^C * error m ≤
      Real.sqrt ((4 * (2^56 + 2)) * ((m:ℝ)^(2*⌈C⌉₊ + 8) / (2:ℝ)^m)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m:ℝ)^C ≤ (m:ℝ)^⌈C⌉₊ := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hm' (Nat.le_ceil C)
  unfold error
  refine (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)).trans ?_
  have hh : 0 ≤ 4 * ((Counting.overhead m 4 : ℝ) + 2) / (2:ℝ)^m := by positivity
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hh]
  calc
    _ ≤ ((m:ℝ)^⌈C⌉₊)^2 * ((4 * (2^56 + 2)) * (m:ℝ)^8 / (2:ℝ)^m) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (overhead_four m hm)
        (by positivity)) (sq_nonneg _)
    _ = _ := by rw [pow_add, mul_comm 2 ⌈C⌉₊, pow_mul]; ring

/-- The rate is uniform for each fixed real exponent, including negative ones. -/
theorem error_rate (C : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)^C * error m) atTop (𝓝 0) := by
  have hg := (tendsto_pow_const_div_const_pow_of_one_lt (2*⌈C⌉₊ + 8)
    (by norm_num : (1:ℝ) < 2)).const_mul (4 * (2^56 + 2))
  have hs := hg.sqrt
  rw [mul_zero, Real.sqrt_zero] at hs
  exact squeeze_zero' (Eventually.of_forall fun m => by unfold error; positivity)
    ((eventually_ge_atTop 1).mono fun m hm => error_majorant m hm C) hs

theorem error_rate_explicit (C : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ)^C *
      Real.sqrt (4 * ((Counting.overhead m 4 : ℝ) + 2) / (2:ℝ)^m)) atTop (𝓝 0) :=
  error_rate C

end GP.OffDiagonal
