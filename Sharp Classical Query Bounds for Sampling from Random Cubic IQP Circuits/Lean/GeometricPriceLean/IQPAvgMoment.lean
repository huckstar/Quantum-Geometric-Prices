import GeometricPriceLean.IQPMomentRate
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.MeanInequalities

/-!
# Averaging the cubic moment estimate over earlier layers

The coordinates of a random row may be dependent. AM–GM bounds the
absolute product for each tuple by the mean of the powers of its entries,
including when sites repeat. Thus a moment bound at each site suffices to
retain the same error rate as for deterministic bounded rows.
-/

namespace GP.AvgMoment
open Finset GP.Cubic GP.Wick GP.Moments
open scoped Classical BigOperators
noncomputable section

variable {m t : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

omit [Nonempty Ω] in
theorem product_bound (b : Ω → Site m → ℝ) (p : Fin t → Site m) {B : ℝ}
    (ht : 0 < t) (hb : ∀ x, (𝔼 i, |b i x| ^ t) ≤ B) :
    (𝔼 i, |term (b i) p|) ≤ B := by
  letI : NeZero t := ⟨ht.ne'⟩
  calc
    _ ≤ 𝔼 i, 𝔼 j, |b i (p j)| ^ t := by
      apply expect_le_expect
      intro i _
      rw [term, abs_prod, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      have h := Real.geom_mean_le_arith_mean_weighted univ
        (fun _ : Fin t => (t:ℝ)⁻¹) (fun j => |b i (p j)| ^ t)
        (fun _ _ => by positivity) (by simp [ht.ne']) (fun _ _ => by positivity)
      simp only [Real.pow_rpow_inv_natCast (abs_nonneg _) ht.ne', ← mul_sum] at h
      rwa [div_eq_inv_mul]
    _ ≤ B := by
      rw [expect_comm]
      exact expect_le univ_nonempty fun j _ => hb (p j)

omit [Nonempty Ω] in
theorem finite_bound (b : Ω → Site m → ℝ) (ht : 0 < t) {B : ℝ}
    (hb : ∀ x, (𝔼 i, |b i x| ^ t) ≤ B) :
    (𝔼 i, |moment (b i) t - gaussian (∑ x, b i x^2) t|) ≤
      (bad m t).card * (B * (1 + (matchCount t : ℝ))) := by
  have hn : 0 ≤ B := (expect_nonneg fun i _ => pow_nonneg (abs_nonneg (b i 0)) t).trans (hb 0)
  simp_rw [discrepancy]
  calc
    _ ≤ 𝔼 i, ∑ p ∈ bad m t, |term (b i) p * (1 - mult t p)| :=
      expect_le_expect fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [expect_sum_comm, ← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro p _
      simp_rw [abs_mul]
      rw [← expect_mul]
      have h : (mult t p : ℝ) ≤ matchCount t := by exact_mod_cast mult_le t p
      exact mul_le_mul (product_bound b p ht hb)
        ((abs_sub _ _).trans (by rw [abs_one, Nat.abs_cast]; gcongr)) (abs_nonneg _) hn

theorem bound (b : Ω → Site m → ℝ) {s : ℝ} (hs : 16 ≤ s) (hm : s^4 = (m:ℝ))
    (t : ℕ) (ht : (t:ℝ) ≤ s) (hb : ∀ x, (𝔼 i, |b i x| ^ t) ≤ (flatBound m s)^t) :
    (𝔼 i, |moment (b i) t - gaussian (∑ x, b i x^2) t|) ≤ Real.exp (-(m:ℝ)/8) := by
  have hB : 0 ≤ flatBound m s := by unfold flatBound; positivity
  rcases Nat.even_or_odd t with ⟨q,hq⟩ | ⟨q,hq⟩
  · rw [hq, ← two_mul] at ht hb ⊢
    by_cases h : 0 < q
    · refine (finite_bound b (by omega) hb).trans (le_trans ?_
        (rate_arithmetic (j := q-1) hs hm ht (by omega)))
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Counting.even_count m q h
    · have hz : q = 0 := by omega
      rw [hz]
      apply expect_le univ_nonempty
      intro i _
      have hc : (0:ℝ) < Fintype.card (Tape m) := by positivity
      simpa [moment, gaussian, hc.ne'] using (Real.exp_pos (-(m:ℝ)/8)).le
  · rw [hq] at ht hb ⊢
    refine (finite_bound b (by omega) hb).trans (le_trans ?_
      (rate_arithmetic (j := q) hs hm ht le_rfl))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcount : (bad m (2*q+1)).card ≤ Counting.overhead m (2*q+1) * (2^m)^q := by
      refine le_trans (card_le_card ?_) (Counting.odd_count m q)
      intro p hp
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩
    exact_mod_cast hcount

end
end GP.AvgMoment
