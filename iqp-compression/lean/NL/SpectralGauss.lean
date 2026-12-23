import NL.SpectralWalsh
import NL.SpectralAlt

/-! Exact quadratic character cancellation by differencing. -/
open LinearMap Module
open scoped BigOperators Classical
namespace GP.Nonlinear.SpectralGauss
noncomputable section
local notation "k" => ZMod 2

variable {V : Type*} [AddCommGroup V] [Module k V] [Fintype V]

lemma char_zero (f : V →ₗ[k] k) (hf : f ≠ 0) :
    ∑ y, walSign (f y) = 0 := by
  obtain ⟨d,hd⟩ : ∃ d, f d ≠ 0 := by
    by_contra hn
    apply hf
    ext x
    exact by by_contra h; exact hn ⟨x,h⟩
  have e : walSign (f d) = -1 := by simp [walSign, hd]
  have h : (∑ y, walSign (f (y+d))) = ∑ y, walSign (f y) :=
    Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)
  simp only [map_add, walSign_add, e, ← Finset.sum_mul] at h
  linarith

theorem gauss_sq (q : V → k) (T : V →ₗ[k] V →ₗ[k] k)
    (hq : ∀ x y, q (x+y) - q x - q y + q 0 = T x y) :
    (∑ x, walSign (q x))^2 ≤ (Fintype.card V : ℝ) * Nat.card (ker T) := by
  have hneg : ∀ a : k, -a=a := by decide
  have hz : ∀ a : k, a+a=0 := by decide
  have hd (x y : V) : q (x+y) + q y = q x + q 0 + T x y := by
    rw [← hq, sub_eq_add_neg, sub_eq_add_neg, hneg, hneg]
    calc
      _ = q (x+y) + q y + (q x + q x) + (q 0 + q 0) := by rw [hz, hz]; simp
      _ = _ := by ac_rfl
  have hi (x : V) :
      ∑ y, walSign (q (x+y)) * walSign (q y) ≤ if T x = 0 then (Fintype.card V : ℝ) else 0 := by
    simp only [← walSign_add, hd]
    simp only [walSign_add, ← Finset.mul_sum]
    by_cases he : T x = 0
    · simp only [he, if_true, zero_apply, walSign_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      unfold walSign
      split <;> split <;> simp
    · rw [if_neg he, char_zero _ he, mul_zero]
  calc
    _ = ∑ x : V, ∑ y : V, walSign (q (x+y)) * walSign (q y) := by
      rw [sq, Fintype.sum_mul_sum, Finset.sum_comm, Finset.sum_comm (f := fun x y =>
          walSign (q (x+y)) * walSign (q y))]
      apply Fintype.sum_congr
      intro y
      symm
      apply Fintype.sum_equiv (Equiv.addRight y)
      intro x
      rfl
    _ ≤ ∑ x : V, if T x = 0 then (Fintype.card V : ℝ) else 0 :=
      Finset.sum_le_sum fun x _ => hi x
    _ = _ := by
      have hc : Nat.card (ker T) = (Finset.univ.filter (fun v => T v = 0)).card := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_subtype _
      rw [hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem rank_bound (q : V → k) (T : V →ₗ[k] V →ₗ[k] k)
    (hq : ∀ x y, q (x+y) - q x - q y + q 0 = T x y)
    {r : ℕ} (hr : 2*r ≤ Module.finrank k (LinearMap.range T)) :
    |∑ x, walSign (q x)| * 2^r ≤ (Fintype.card V : ℝ) := by
  letI : Module.Finite k V := Module.Finite.of_finite
  have hc : Nat.card (ker T) * (2^r)^2 ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k) (V := V),
      Module.natCard_eq_pow_finrank (K := k) (V := ker T),
      Nat.card_eq_fintype_card (α := k), ZMod.card, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := T.finrank_range_add_finrank_ker
    omega
  have h : (Nat.card (ker T) : ℝ) * (2^r)^2 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hc
  have hsq : (|∑ x, walSign (q x)| * 2^r)^2 ≤ (Fintype.card V : ℝ)^2 := by
    rw [mul_pow, sq_abs, sq (Fintype.card V : ℝ)]
    apply (mul_le_mul_of_nonneg_right (gauss_sq q T hq) (sq_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

theorem deriv_sq (F : V → k) (h : V) (T : AltForm V)
    (hT : ∀ x y, let q := fun z => F (z+h) + F z
                 q (x+y) - q x - q y + q 0 = T.form x y) :
    derivSum F h ^ 2 ≤ (T.nullSize : ℝ) := by
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  rw [derivSum, div_pow, Real.sq_sqrt hn.le, div_le_iff₀ hn, mul_comm (T.nullSize : ℝ)]
  exact gauss_sq (fun z => F (z+h) + F z) T.form hT

end
end GP.Nonlinear.SpectralGauss

