import GeometricPriceLean.IQPGrid
import GeometricPriceLean.IQPTaylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Error in the paired fixed-point recurrence

Each quotient is rounded towards zero. The invariant below follows the
integer accumulators through every pair of real Taylor terms.
-/

namespace GP.Grid
set_option maxRecDepth 8192
noncomputable section

private def num (x p j : ℕ) := x ^ (p + 1 + 2*j) * scale
private def den (p j : ℕ) := 1000 ^ (p + 1 + 2*j) * 2^j * j.factorial
private def quot (x p j : ℕ) := num x p j / (den p j * (p + 1 + 2*j))
private def raw (x p j : ℕ) : ℝ :=
  ((x : ℝ) / 1000) ^ (p + 1 + 2*j) /
    (2^j * (j.factorial : ℝ) * ((p + 1 + 2*j : ℕ) : ℝ))

private theorem num_succ (x p j : ℕ) : num x p (j+1) = num x p j * x^2 := by
  unfold num
  rw [show p + 1 + 2*(j+1) = p + 1 + 2*j + 2 by omega, pow_add]
  ring

private theorem den_succ (p j : ℕ) : den p (j+1) = den p j * 2000000 * (j+1) := by
  unfold den
  rw [show p + 1 + 2*(j+1) = p + 1 + 2*j + 2 by omega, pow_add, pow_succ, Nat.factorial_succ]
  ring

private theorem quot_bound (x p j : ℕ) :
    |(quot x p j : ℝ) - scale * raw x p j| ≤ 1 := by
  have heq : (scale : ℝ) * raw x p j = (num x p j : ℝ) / ↑(den p j * (p + 1 + 2*j)) := by
    unfold raw num den
    push_cast
    rw [div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ring
  rw [heq, quot, ← Nat.floor_natCast (R := ℝ) (num x p j), ← Nat.floor_div_natCast]
  rw [Nat.floor_natCast]
  rw [abs_le]
  constructor
  · linarith [Nat.lt_floor_add_one ((num x p j : ℝ) / ↑(den p j * (p + 1 + 2*j)))]
  · linarith [Nat.floor_le (show (0 : ℝ) ≤ (num x p j : ℝ) / ↑(den p j * (p + 1 + 2*j))
        by positivity)]

private def taylorSum (x p n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ)^j * raw x p j

private theorem taylorSum_pair (x p j : ℕ) (hs : (-1 : ℝ)^j = 1) :
    taylorSum x p (j+2) = taylorSum x p j + raw x p j - raw x p (j+1) := by
  unfold taylorSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, hs]
  ring

-- Abstracting the two large multipliers keeps the symbolic successor
-- equation from unfolding natural multiplication by a large numeral.
private def gen (x p c d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Int
| 0, _, _, _, a, b => Int.ofNat a - Int.ofNat b
| k+1,j,u,v,a,b =>
  gen x p c d k (j+2) (u*x^4) (v*c*(j+1)*(j+2))
    (a+u/(v*(p+1+2*j))) (b+u*x^2/(v*d*(j+1)*(p+3+2*j)))

private theorem eqgen (x p : Nat) : terms x p = gen x p 4000000000000 2000000 := by delta terms gen; delta terms.match_1 gen.match_1; rfl
private theorem stepGen (x p c d k j u v a b : Nat) :
    gen x p c d (k+1) j u v a b =
    gen x p c d k (j+2) (u*x^4) (v*c*(j+1)*(j+2))
    (a+u/(v*(p+1+2*j))) (b+u*x^2/(v*d*(j+1)*(p+3+2*j))) := by rfl
private theorem step_terms (x p k j u v a b : Nat) :
    terms x p (k+1) j u v a b =
    terms x p k (j+2) (u*x^4) (v*4000000000000*(j+1)*(j+2))
    (a+u/(v*(p+1+2*j))) (b+u*x^2/(v*2000000*(j+1)*(p+3+2*j))) := by rw [eqgen,stepGen]

private theorem pair_step (x p k j a b : ℕ) :
    terms x p (k+1) j (num x p j) (den p j) a b =
    terms x p k (j+2) (num x p (j+2)) (den p (j+2))
      (a + quot x p j) (b + quot x p (j+1)) := by
  rw [step_terms]
  have hnum : num x p (j+2) = num x p j * x^4 := by
    rw [num_succ, num_succ]
    ring
  have hden : den p (j+2) = den p j * 4000000000000 * (j+1) * (j+2) := by
    rw [den_succ, den_succ]
    ring
  rw [hnum, hden, quot, quot, num_succ, den_succ,
    show p+1+2*(j+1) = p+3+2*j by omega]

private theorem recurrence (x p k j a b : ℕ)
    (hs : (-1 : ℝ)^j = 1)
    (hacc : |(a : ℝ) - b - scale * taylorSum x p j| ≤ j) :
    |(terms x p k j (num x p j) (den p j) a b : ℝ) -
      scale * taylorSum x p (j + 2*k)| ≤ ↑(j + 2*k) := by
  induction k generalizing j a b with
  | zero =>
    have hh : terms x p 0 j (num x p j) (den p j) a b = (a : ℤ) - b := rfl
    rw [hh]
    simpa using hacc
  | succ k ih =>
    rw [pair_step, show j + 2*(k+1) = j+2 + 2*k by omega]
    apply ih
    · rw [pow_add, hs]; norm_num
    · rw [taylorSum_pair _ _ _ hs]
      push_cast
      have h1 := abs_le.mp (quot_bound x p j)
      have h2 := abs_le.mp (quot_bound x p (j+1))
      have h3 := abs_le.mp hacc
      rw [abs_le]
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

private theorem taylorSum_eq (x p n : ℕ) :
    taylorSum x p n = GP.Taylor.primitive n p (x / 1000) := by
  unfold taylorSum GP.Taylor.primitive raw
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_div_assoc]

/-- Rounding error for an endpoint in thousandths at any nonnegative
integer power p. There are 90 pairs of terms and 180 quotients. -/
theorem endpoint_rounding (x p : ℕ) :
    |(endpoint x p : ℝ) / scale - GP.Taylor.primitive 180 p (x / 1000)| ≤
      180 / (10 : ℝ)^25 := by
  have h := recurrence x p 90 0 0 0 (by norm_num) (by simp [taylorSum])
  have hstart : num x p 0 = x^(p+1)*scale := by simp [num]
  have hd : den p 0 = 1000^(p+1) := by simp [den]
  rw [hstart, hd, taylorSum_eq, show 0 + 2*90 = 180 by rfl] at h
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  have hcast : (10 : ℝ)^25 = scale := by norm_num [scale]
  have heq (a b : ℝ) : a / scale - b = (a - scale * b) / scale := by
    rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
  rw [hcast, heq, abs_div, abs_of_pos hs, div_le_div_iff_of_pos_right hs]
  rw [show ((180 : ℕ) : ℝ) = 180 by norm_num] at h
  exact h

/-- The joint endpoint error includes both Taylor truncation and integer
rounding, for the range actually used by the certificate. -/
theorem endpoint_error (x p : ℕ) (hx : x ≤ 9000) (hp : p ≤ 2) :
    |(endpoint x p : ℝ) / scale -
      (∫ t in (0 : ℝ)..((x : ℝ) / 1000), t^p * Real.exp (-(t^2/2)))| <
      181 / (10 : ℝ)^25 := by
  have hlim : |(x : ℝ) / 1000| ≤ 9 := by
    have h : (x : ℝ) ≤ 9000 := by exact_mod_cast hx
    rw [abs_of_nonneg (by positivity)]
    linarith
  have ht := GP.Taylor.primitive_180_error p hp hlim
  rw [abs_sub_comm] at ht
  have h := add_lt_add_of_le_of_lt (endpoint_rounding x p) ht
  apply lt_of_le_of_lt (abs_sub_le _ (GP.Taylor.primitive 180 p (x / 1000)) _)
  linarith only [h]

end
end GP.Grid
