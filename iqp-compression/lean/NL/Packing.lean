import NL.Spectral

/-! A finite packing bound for arbitrary encoders and decoder centers. -/
namespace GP.Nonlinear
open Finset
noncomputable section
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def halfL1 (P Q : Y → ℝ) : ℝ := (∑ y, |P y - Q y|) / 2

lemma halfL1_triangle (P Q R : Y → ℝ) :
    halfL1 P Q ≤ halfL1 P R + halfL1 Q R := by
  unfold halfL1
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro y _
  rw [abs_sub_comm (Q y) (R y)]
  exact abs_sub_le _ _ _

/-- On a separated set, each message covers at most one input with
error strictly below half the separation. All other inputs pay at least
half the separation in total variation. -/
theorem packing_bound (S : Finset X) (P : X → Y → ℝ) (encode : X → Z) (Q : Z → Y → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → δ ≤ halfL1 (P x) (P x')) :
    δ * S.card ≤ δ * Fintype.card Z + 2 * ∑ x, halfL1 (P x) (Q (encode x)) := by
  classical
  let e := fun x => halfL1 (P x) (Q (encode x))
  let A := S.filter (fun x => e x < δ / 2)
  have hi : A.card ≤ Fintype.card Z := by
    rw [← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun x : A => encode x.val)
    intro x y h
    apply Subtype.ext
    by_contra hne
    obtain ⟨hx,ex⟩ := mem_filter.mp x.property
    obtain ⟨hy,ey⟩ := mem_filter.mp y.property
    have ht := (hsep x.val hx y.val hy hne).trans (halfL1_triangle _ _ (Q (encode y.val)))
    change encode x.val = encode y.val at h
    unfold e at ex ey
    rw [h] at ex
    linarith
  have he : (δ / 2) * (S \ A).card ≤ ∑ x, e x := by
    calc
      _ = ∑ _x ∈ S \ A, δ / 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ S \ A, e x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
        exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hs,h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
        unfold e halfL1
        positivity
  have hc : ((S \ A).card : ℝ) + A.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset _ _)
  have hi' : (A.card : ℝ) ≤ Fintype.card Z := by exact_mod_cast hi
  rw [← hc, mul_add]
  change _ ≤ δ * Fintype.card Z + 2 * ∑ x, e x
  linarith only [he, mul_le_mul_of_nonneg_left hi' hδ]

/-- A certificate of 708 pairwise separated laws among 1024 equally
likely inputs forces at least 10 bits at one percent mean error. -/
theorem packing_ten_bits (S : Finset X) (P : X → Y → ℝ) (encode : X → Z) (Q : Z → Y → ℝ)
    {k : ℕ} (hx : Fintype.card X = 1024) (hs : S.card = 708)
    (hsep : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → 1/8 ≤ halfL1 (P x) (P x'))
    (he : uavg (fun x => halfL1 (P x) (Q (encode x))) ≤ 1/100)
    (hz : Fintype.card Z ≤ 2^k) : 10 ≤ k := by
  have h := packing_bound S P encode Q (by norm_num : (0:ℝ) ≤ 1/8) hsep
  rw [hs] at h
  rw [uavg,hx] at he
  by_contra hk
  have hcard := hz.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 9 by omega))
  have hr : (Fintype.card Z : ℝ) ≤ 512 := by exact_mod_cast hcard
  norm_num at he h
  linarith

end
end GP.Nonlinear
