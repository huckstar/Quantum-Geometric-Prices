import GeometricPriceLean.IQPTVRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Error budget for the smoothed product test

Each coordinate may have a different variance. Only the common lower
bound on the variances and the size of the index set enter the estimate.
-/

namespace GP.TVRate
open Real Filter

theorem product_bound (u : ℝ) (hu : 64 ≤ u) {ι : Type} [Fintype ι]
    (hd : (Fintype.card ι : ℝ) ≤ u) (v : ι → NNReal)
    (hv : ∀ i, 1 / u ≤ (v i : ℝ)) {A : ℝ} (hA : 0 ≤ A)
    (hupper : A ≤ Real.exp (u^6)) :
    A * (Real.exp (-(u^20)) +
      2 * ∑ i, 2 * Real.exp (-(v i : ℝ) * (u^5)^2 / 2)) ≤ Real.exp (-(u^6)) := by
  have hpos : 0 < u := by linarith only [hu]
  have hone : 1 ≤ u := by linarith only [hu]
  obtain ⟨h₁, h₂, _⟩ := tail_exponents u hu
  let B := Real.exp (-(4*u^6))
  have hb : 0 ≤ B := (Real.exp_pos _).le
  have hi (i : ι) : Real.exp (-(v i : ℝ) * (u^5)^2 / 2) ≤ B := by
    apply Real.exp_le_exp.mpr
    have hvar : 1 / u^2 ≤ (v i : ℝ) :=
      (one_div_le_one_div_of_le hpos (by nlinarith only [hone])).trans (hv i)
    apply le_trans _ h₂
    have h := mul_le_mul_of_nonneg_right hvar (sq_nonneg (u^5))
    rw [div_mul_eq_mul_div, one_mul] at h
    rw [neg_mul, neg_div (u^2) ((u^5)^2)]
    exact div_le_div_of_nonneg_right (neg_le_neg h) zero_le_two
  have hsum : (∑ i, 2 * Real.exp (-(v i : ℝ) * (u^5)^2 / 2)) ≤
      (Fintype.card ι : ℝ) * (2 * B) := by
    calc
      _ ≤ ∑ _i : ι, 2 * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) zero_le_two
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : 1 + 4 * (Fintype.card ι : ℝ) ≤ Real.exp (u^6) := by
    have hs := pow_le_pow_right₀ hone (show 2 ≤ 6 by decide)
    nlinarith only [Real.add_one_le_exp (u^6), hu, hd, hs]
  calc
    _ ≤ A * (B + 2 * ((Fintype.card ι : ℝ) * (2 * B))) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.exp_le_exp.mpr h₁)
        (mul_le_mul_of_nonneg_left hsum zero_le_two)) hA
    _ = A * ((1 + 4 * (Fintype.card ι : ℝ)) * B) := by ring
    _ ≤ Real.exp (u^6) * (Real.exp (u^6) * B) :=
      mul_le_mul hupper (mul_le_mul_of_nonneg_right hc hb) (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      unfold B
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [show 0 ≤ u^6 by positivity]

/-- Any fixed real power of the logarithm is eventually within the
exponent budget for `u = m^(1/100)`. -/
theorem log_power_budget (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, (Real.log (m : ℝ))^C ≤ ((m : ℝ)^((1 : ℝ)/100))^6 := by
  have hm : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := isLittleO_log_rpow_rpow_atTop C
    (by norm_num : (0 : ℝ) < (1 : ℝ) / 100 * ((6 : ℕ) : ℝ))
  filter_upwards [hm.eventually h.eventuallyLE] with m hle
  change ‖(Real.log (m : ℝ))^C‖ ≤ ‖(m : ℝ)^((1:ℝ) / 100 * ((6 : ℕ) : ℝ))‖ at hle
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg _), Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)] at hle
  exact (le_abs_self _).trans hle

end GP.TVRate
