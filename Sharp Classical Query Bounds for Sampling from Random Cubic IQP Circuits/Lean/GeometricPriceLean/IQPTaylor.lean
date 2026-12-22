import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Gaussian primitives for the one-percent witness

This file bounds the error from truncating the real exponential in
the two integrals used for the band test. It works with exact real
numbers and separates Taylor error from endpoint rounding.
-/

namespace GP.Taylor

open Set
open scoped Nat

noncomputable section

/-- First n terms of exp(-u). -/
def expPoly (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ)^k * u^k / (k.factorial : ℝ)

/-- The interval derivative agrees with the ordinary exponential derivative
even at the expansion point, which is a boundary point of the interval. -/
theorem exp_neg_deriv (n : ℕ) {u t : ℝ} (hu : 0 < u) (ht : t ∈ Icc 0 u) :
    iteratedDerivWithin n (fun z : ℝ => Real.exp (-z)) (Icc 0 u) t =
      (-1 : ℝ)^n * Real.exp (-t) := by
  let f (z : ℝ) := Real.exp (-z)
  have hf : ContDiff ℝ n f := contDiff_id.neg.exp
  have heq : iteratedDerivWithin n f (Icc 0 u) t = iteratedDeriv n f t := by
    unfold iteratedDerivWithin iteratedDeriv
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hu) hf.contDiffAt ht]
  rw [heq]
  simpa only [f, neg_one_mul] using congrFun (iteratedDeriv_exp_const_mul n (-1)) t

/-- Lagrange remainder on the negative half-line. Since the intermediate
exponential is at most one, no factor exp(u) is lost. -/
theorem expPoly_error (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - expPoly (n+1) u| ≤ u^(n+1) / ((n+1).factorial : ℝ) := by
  rcases eq_or_lt_of_le hu with heq | hu
  · subst u
    simp [expPoly, Finset.sum_range_succ']
  let f (z : ℝ) := Real.exp (-z)
  have hdiff : ContDiffOn ℝ ((n+1 : ℕ) : WithTop ℕ∞) f (Icc 0 u) := by
    exact contDiff_id.neg.exp.contDiffOn
  have hpoly : taylorWithinEval f n (Icc 0 u) 0 u = expPoly (n+1) u := by
    rw [taylor_within_apply, expPoly]
    refine Finset.sum_congr rfl ?_
    intro k _
    unfold f
    rw [exp_neg_deriv k hu (left_mem_Icc.mpr hu.le)]
    simp only [sub_zero, neg_zero, Real.exp_zero, mul_one, smul_eq_mul]
    ring
  have hd : DifferentiableOn ℝ (iteratedDerivWithin n f (Icc 0 u)) (Ioo 0 u) :=
    (hdiff.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self)
      (uniqueDiffOn_Icc hu)).mono Ioo_subset_Icc_self
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange hu
    (hdiff.of_le (mod_cast n.le_succ)) hd
  rw [hpoly] at he
  unfold f at he
  rw [he, exp_neg_deriv (n+1) hu (Ioo_subset_Icc_self ht), sub_zero]
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hu _), Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (pow_nonneg hu.le _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))) (Nat.cast_nonneg _)

/-- Exact primitive of the finite polynomial with weight t^p. The
denominator and powers are those in the integer endpoint calculation. -/
def primitive (n p : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ)^k * x^(p+1+2*k) /
      (2^k * (k.factorial : ℝ) * ((p+1+2*k : ℕ) : ℝ))

/-- Exact termwise integration, including the orientation for x < 0. -/
theorem integrate_poly (n p : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, t^p * expPoly n (t^2 / 2)) = primitive n p x := by
  let c (k : ℕ) : ℝ := (-1 : ℝ)^k / (2^k * (k.factorial : ℝ))
  let term (k : ℕ) (t : ℝ) := c k * t^(p+2*k)
  have hfun : (fun t : ℝ => t^p * expPoly n (t^2 / 2)) =
      fun t => ∑ k ∈ Finset.range n, term k t := by
    funext t
    rw [expPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    unfold term c
    rw [pow_add, pow_mul, div_pow]
    ring
  have hc (k : ℕ) : Continuous (term k) :=
    continuous_const.mul (continuous_id.pow _)
  rw [hfun, intervalIntegral.integral_finset_sum (f := term)
    (fun k _ => (hc k).intervalIntegrable _ _), primitive]
  refine Finset.sum_congr rfl ?_
  intro k _
  unfold term
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, show p+1+2*k = p+2*k+1 by omega, Nat.cast_add_one]
  unfold c
  rw [div_mul_div_comm]

/-- Uniform bound for the weighted integrand on the whole interval
[-9,9]. The cases p = 0 and p = 2 share the same upper bound. -/
theorem weighted_error (n p : ℕ) (hp : p ≤ 2) {t : ℝ} (ht : |t| ≤ 9) :
    |t^p * Real.exp (-(t^2 / 2)) - t^p * expPoly (n+1) (t^2 / 2)| ≤
      9^(2*(n+1)+2) / (2^(n+1) * ((n+1).factorial : ℝ)) := by
  have hs : 0 ≤ t^2 / 2 := by positivity
  have hu : t^2 / 2 ≤ (9 : ℝ)^2 / 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hw : |t|^p ≤ (9 : ℝ)^2 :=
    (pow_le_pow_left₀ (abs_nonneg t) ht p).trans (pow_le_pow_right₀ (by norm_num) hp)
  rw [← mul_sub, abs_mul, abs_pow]
  calc
    _ ≤ (9 : ℝ)^2 * (((9 : ℝ)^2 / 2)^(n+1) / ((n+1).factorial : ℝ)) := by
      apply mul_le_mul hw _ (abs_nonneg _) (by norm_num)
      exact (expPoly_error n hs).trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hs hu (n+1)) (Nat.cast_nonneg _))
    _ = _ := by
      rw [pow_add (9 : ℝ) (2 * (n+1)) 2, pow_mul, div_pow, div_div, ← mul_div_assoc, mul_comm]

/-- The integrated error for the first n+1 terms, with either weight.
Only a supremum bound on the integrand and the interval length enter. -/
theorem integrated_error (n p : ℕ) (hp : p ≤ 2) {x : ℝ} (hx : |x| ≤ 9) :
    |(∫ t in (0 : ℝ)..x, t^p * Real.exp (-(t^2/2))) - primitive (n+1) p x| ≤
      9^(2*(n+1)+3) / (2^(n+1) * ((n+1).factorial : ℝ)) := by
  let f (t : ℝ) := t^p * Real.exp (-(t^2/2))
  let g (t : ℝ) := t^p * expPoly (n+1) (t^2/2)
  let C : ℝ := 9^(2*(n+1)+2) / (2^(n+1) * ((n+1).factorial : ℝ))
  have hf : Continuous f := by
    unfold f
    exact (continuous_id.pow _).mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).div_const _).neg)
  have hg : Continuous g := by
    unfold g expPoly
    refine (continuous_id.pow _).mul (continuous_finset_sum _ (fun k _ => ?_))
    exact (continuous_const.mul (((continuous_id.pow 2).div_const _).pow k)).div_const _
  have hbound : ∀ t ∈ uIoc 0 x, ‖f t - g t‖ ≤ C := by
    intro t ht
    have ht' : |t| ≤ 9 := by
      rw [abs_le] at hx ⊢
      rcases mem_uIoc.mp ht with h | h <;> constructor <;> linarith
    rw [Real.norm_eq_abs]
    exact weighted_error n p hp ht'
  rw [← integrate_poly]
  change |(∫ t in (0 : ℝ)..x, f t) - (∫ t in (0 : ℝ)..x, g t)| ≤ _
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => f t - g t)
    hbound).trans ?_
  rw [sub_zero]
  calc
    _ ≤ C * 9 := mul_le_mul_of_nonneg_left hx (by unfold C; positivity)
    _ = _ := by
      unfold C
      rw [div_mul_eq_mul_div, ← pow_succ]

/-- Arithmetic comparison for the stated common error bound. -/
theorem bound_180 :
    (9 : ℝ)^363 / (2^180 * (Nat.factorial 180 : ℝ)) < 1 / 10^25 := by
  have hnat : (9 : ℕ)^363 * 10^25 < 2^180 * Nat.factorial 180 := by decide +kernel
  have hpos : (0 : ℝ) < (Nat.factorial 180 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hnat

/-- Uniform 180-term Taylor certificate for the two weighted Gaussian
primitives used in the manuscript, before integer rounding. -/
theorem primitive_180_error (p : ℕ) (hp : p ≤ 2) {x : ℝ} (hx : |x| ≤ 9) :
    |(∫ t in (0 : ℝ)..x, t^p * Real.exp (-(t^2/2))) - primitive 180 p x| <
      1 / (10 : ℝ)^25 :=
  (integrated_error 179 p hp hx).trans_lt bound_180

end

end GP.Taylor
