import NL.Split

/-!
# Translation averaging

Two independent, uniformly chosen additions to the one-control coefficients
suffice for the density estimate. This argument needs neither the size of
the fiber of the shift map nor a canonical choice of residual.
-/
namespace GP.Nonlinear

open Finset
open scoped Classical
noncomputable section

/-- A finite enumeration, for uses of `letI` in the probability statements. -/
def drawFintype (n p : ℕ) : Fintype (Amplify.Draw p (Offset n)) :=
  Fintype.ofInjective (fun M : Amplify.Draw p (Offset n) => (M : CDir p → Offset n))
    (fun _ _ h => LinearMap.ext (congrFun h))

namespace Coverage

variable {D : Type*} [Fintype D] [AddCommGroup D]

omit [AddCommGroup D] in
theorem two_step (C : D → Prop) (T : D → D → Prop)
    (hc : 256 * (univ.filter fun M => ¬ C M).card ≤ Fintype.card D)
    (hz : ∀ M, C M → 256 * (univ.filter fun Z => ¬ T M Z).card ≤ Fintype.card D) :
    256 * (∑ M, ∑ Z, if ¬ T M Z then 1 else 0) ≤ 2 * Fintype.card D ^ 2 := by
  let N := Fintype.card D
  have each (M : D) : 256 * (∑ Z, if ¬ T M Z then 1 else 0) ≤
      N + (if ¬ C M then 1 else 0) * (256 * N) := by
    rw [← card_filter]
    by_cases h : C M
    · rw [if_neg (not_not.mpr h), zero_mul, add_zero]
      exact hz M h
    · rw [if_pos h, one_mul]
      have hl := card_filter_le univ (fun Z => ¬ T M Z)
      rw [card_univ] at hl
      exact (Nat.mul_le_mul_left _ hl).trans (Nat.le_add_left _ _)
  rw [mul_sum]
  apply (sum_le_sum (fun M _ => each M)).trans
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_mul, ← card_filter]
  have hd := Nat.mul_le_mul_right N hc
  change N * N + _ ≤ 2 * N^2
  rw [mul_left_comm, ← mul_assoc]
  change _ ≤ N * N at hd
  rw [sq]
  omega

theorem translate {A : Type*} [Fintype A] [AddCommGroup A]
    (B : A → ℕ) (f : D → D → A)
    (hb : ∀ x : A, 256 * (∑ i, ∑ j, B (x + f i j)) ≤ 2 * Fintype.card D ^ 2) :
    256 * (∑ x, B x) ≤ 2 * Fintype.card A := by
  have eh (i : D) : (∑ x : A, ∑ j : D, B (x + f i j)) =
      Fintype.card D * ∑ x : A, B x := by
    rw [sum_comm]
    have he (j : D) : (∑ x : A, B (x + f i j)) = ∑ x : A, B x :=
      Fintype.sum_equiv (Equiv.addRight (f i j)) _ _ (fun _ => rfl)
    simp only [he, sum_const, card_univ, smul_eq_mul]
  have ht := sum_le_sum (s := univ) (fun x _ => hb x)
  rw [← mul_sum, sum_comm] at ht
  simp only [eh, sum_const, card_univ, smul_eq_mul] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (Fintype.card D)^2 from pow_pos Fintype.card_pos _)
  calc
    _ = 256 * (Fintype.card D * (Fintype.card D * ∑ x : A, B x)) := by ring
    _ ≤ _ := ht
    _ = _ := by ring

end Coverage

theorem coverage (n p : ℕ) [Fintype (Amplify.Draw p (Offset n))]
    (H : CInput n p → Prop) (C : Amplify.Draw p (Offset n) → Prop)
    (hc : 256 * (univ.filter fun M => ¬ C M).card ≤ Fintype.card (Amplify.Draw p (Offset n)))
    (hz : ∀ X : CInput n p, Residual X → ∀ M, C M →
      256 * (univ.filter fun Z => ¬ H (X + shift M Z)).card ≤ Fintype.card (Amplify.Draw p (Offset n))) :
    ∃ G : Finset (CInput n p), 99 * Fintype.card (CInput n p) ≤ 100 * G.card ∧
      ∀ x ∈ G, H x := by
  let B : CInput n p → ℕ := fun x => if ¬ H x then 1 else 0
  have ht : 256 * (∑ x, B x) ≤ 2 * Fintype.card (CInput n p) := by
    apply Coverage.translate B shift
    intro x
    obtain ⟨X,M₀,Z₀,hX,rfl⟩ := exists_residual x
    have he : (∑ M, ∑ Z, B (X + shift M₀ Z₀ + shift M Z)) =
        ∑ M, ∑ Z, B (X + shift M Z) := by
      apply Fintype.sum_equiv (Equiv.addLeft M₀)
      intro M
      apply Fintype.sum_equiv (Equiv.addLeft Z₀)
      intro Z
      rw [add_assoc, ← shift_add]
      rfl
    rw [he]
    exact Coverage.two_step C (fun M Z => H (X + shift M Z)) hc (hz X hX)
  refine ⟨univ.filter H,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have hs : (univ.filter H).card + (∑ x, B x) = Fintype.card (CInput n p) := by
    rw [card_filter, ← sum_add_distrib]
    have he (x : CInput n p) : (if H x then 1 else 0) + B x = 1 := by
      by_cases hx : H x <;> simp [B, hx]
    simp [he]
  omega

end
end GP.Nonlinear
