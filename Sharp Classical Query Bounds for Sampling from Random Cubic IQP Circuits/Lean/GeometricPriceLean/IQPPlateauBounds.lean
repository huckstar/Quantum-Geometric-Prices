import GeometricPriceLean.IQPFaces
import GeometricPriceLean.IQPMasks

/-!
# Disjoint pairs and exceptional contributions

Each exceptional label face has four elements. Distinct pairs are disjoint,
so only the diagonal contributes to the overlap error.
-/
noncomputable section
namespace GP.Plateau
open GP.Cubic Finset Filter
open scoped Classical BigOperators

theorem pairs (m : ℕ) : ∃ A : Fin (m/2) → Finset (Fin m),
    (∀ i, (A i).card = 2) ∧ (∀ i j, i ≠ j → Disjoint (A i) (A j)) := by
  have hc : Fintype.card (Fin (m/2) × Fin 2) ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => univ.image (fun j => e (i,j)),?_,?_⟩
  · intro i
    have hi : Function.Injective (fun j => e (i,j)) :=
      fun _ _ h => congrArg Prod.snd (e.injective h)
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro i j h
    apply disjoint_left.mpr
    intro a hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,he⟩ := mem_image.mp hj
    exact h (congrArg Prod.fst (e.injective he.symm))

theorem exceptions (L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧
      (∀ A : Fin (m/2) → Finset (Fin m), (∀ i, (A i).card = 2) →
        (𝔼 i, 𝔼 y : Site m, 𝔼 z : Site m, if z ∈ Face.face (A i) y then L^2 else 0) ≤ ε) ∧
      (𝔼 i : Fin (m/2), 𝔼 j : Fin (m/2), if i = j then L^2 else 0) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*L^2 / ε)
  filter_upwards [eventually_ge_atTop (2*n+2)] with m hm
  have hd : 0 < m/2 := by omega
  haveI : NeZero (m/2) := ⟨hd.ne'⟩
  have h (d : ℕ) (hnd : n ≤ d) : 4*L^2 ≤ ε * (d:ℝ) := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp (hn.le.trans (Nat.cast_le.mpr hnd))
  refine ⟨by omega,?_,?_⟩
  · intro A ha
    apply expect_le univ_nonempty
    intro i _
    apply expect_le univ_nonempty
    intro y _
    rw [Fintype.expect_eq_sum_div_card,site_card,← sum_filter,filter_mem_eq_inter,
      univ_inter,sum_const,Face.card_face,ha,nsmul_eq_mul]
    norm_num
    have hb := h (2^m) ((show n ≤ m by omega).trans Nat.lt_two_pow_self.le)
    push_cast at hb
    exact (div_le_iff₀ (by positivity)).mpr hb
  · apply expect_le univ_nonempty
    intro i _
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    simp only [sum_ite_eq,mem_univ,↓reduceIte]
    apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr
    linarith only [h (m/2) (by omega),sq_nonneg L]

end GP.Plateau
