import NL.BlockProjection

/-!
# A single good event for every perturbation

The random bits counted here are the entries of a rectangular cross-block.
All remaining matrix entries and all entries of D may be arbitrary, even
chosen after the random cross-block has been seen.
-/
namespace GP.Nonlinear
open Module LinearMap
open scoped Classical
noncomputable section

variable {k V J I T : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Fintype J] [Fintype I] [Fintype T]

/-- The polar matrix, on the full coordinate set T, in block order. -/
def fullBlock (A : Forms k V J) (H : V →ₗ[k] V →ₗ[k] k) (M : Draw k J T)
    (D : T → T → k) : (T → V) →ₗ[k] (T → V →ₗ[k] k) :=
  blockMap A M + blockMap (fun _ : Unit => H) (fun i t => D i t.2)

/-- Evaluation of one scalar output component of the random block. -/
theorem block_eval (A : Forms k V J) (M : Draw k J T)
    (x : T → V) (i : T) (y : V) :
    ((blockMap A M x) i) y = ∑ j : J, ∑ r : T, M i (j,r) * A j (x r) y := by
  change (rowMap A x (M i)) y = _
  simp only [rowMap, Fintype.linearCombination_apply, Fintype.sum_prod_type,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The full matrix on an input supported at one block. -/
theorem fullBlock_single (A : Forms k V J) (H : V →ₗ[k] V →ₗ[k] k) (M : Draw k J T)
    (D : T → T → k) (i r : T) (x y : V) :
    (fullBlock A H M D (Pi.single r x) i) y =
      (∑ j, M i (j,r) * A j x y) + D i r * H x y := by
  have act (B : V →ₗ[k] V →ₗ[k] k) (t : T) (a : k) :
      a * B ((Pi.single r x : T → V) t) y = if t = r then a * B x y else 0 := by
    by_cases h : t = r
    · subst t
      simp
    · simp [Pi.single_apply, h, Ne.symm h]
  simp only [fullBlock, LinearMap.add_apply, Pi.add_apply, block_eval, act]
  simp

/-- Selecting the entries indexed by the designated rows and columns. -/
def drawRestrict (row col : I → T) (M : Draw k J T) : Draw k J I :=
  fun i j => M (row i) (j.1, col j.2)

theorem project_fullBlock [FiniteDimensional k V]
    (A : Forms k V J) (H : V →ₗ[k] V →ₗ[k] k)
    (S : Submodule k V) (hS : ∀ x ∈ S, ∀ y ∈ S, H x y = 0)
    (row col : I → T) (M : Draw k J T) (D : T → T → k) :
    finrank k (range (blockMap (fun j => restrictForm (A j) S) (drawRestrict row col M))) ≤
      finrank k (range (fullBlock A H M D)) := by
  let U : (T → V →ₗ[k] k) →ₗ[k] (I → S →ₗ[k] k) :=
    LinearMap.pi fun i => (LinearMap.lcomp k k S.subtype).comp
      (LinearMap.proj (φ := fun _ : T => V →ₗ[k] k) (row i))
  have hsub : range (blockMap (fun j => restrictForm (A j) S) (drawRestrict row col M)) ≤
      (range (fullBlock A H M D)).map U := by
    rintro _ ⟨x,rfl⟩
    let v : T → V := ∑ r : I, Pi.single (col r) (x r).val
    refine ⟨fullBlock A H M D v, ⟨v,rfl⟩, ?_⟩
    funext i
    apply LinearMap.ext
    intro y
    change (fullBlock A H M D v (row i)) y.val = _
    rw [block_eval]
    simp only [v, map_sum, Finset.sum_apply, LinearMap.sum_apply, fullBlock_single,
      hS _ (x _).property _ y.property, mul_zero, add_zero]
    rw [Finset.sum_comm]
    rfl
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le U _)

/-- An exceptional cross-block can be completed to a low-rank matrix by
some choice of the other entries and the adversarial matrix D. -/
def badCompletion (A : Forms k V J) (H : V →ₗ[k] V →ₗ[k] k)
    (row col : I → T) (cutoff : ℕ) (R : Draw k J I) : Prop :=
  ∃ (M : Draw k J T) (D : T → T → k), drawRestrict row col M = R ∧
    finrank k (range (fullBlock A H M D)) ≤ cutoff

theorem badCompletion_count [FiniteDimensional k V] [Finite V] [Fintype k]
    (A : Forms k V J) (H : V →ₗ[k] V →ₗ[k] k)
    (S : Submodule k V) (hS : ∀ x ∈ S, ∀ y ∈ S, H x y = 0)
    (hsep : Separates (fun j => restrictForm (A j) S))
    (row col : I → T) (cutoff : ℕ) (hcut : 2 * cutoff ≤ Fintype.card I * finrank k S) :
    Nat.card {R : Draw k J I // badCompletion A H row col cutoff R} *
        Nat.card k ^ cutoff ≤
      Nat.card k ^ (finrank k V * finrank k V) * Nat.card (Draw k J I) := by
  let C : Forms k S J := fun j => restrictForm (A j) S
  let bad (R : Draw k J I) : Prop :=
    2 * finrank k (range (blockMap C R)) ≤ Fintype.card I * finrank k S
  have hsub (R : Draw k J I) (h : badCompletion A H row col cutoff R) : bad R := by
    obtain ⟨M,D,rfl,hMd⟩ := h
    exact le_trans (Nat.mul_le_mul_left 2
      ((project_fullBlock A H S hS row col M D).trans hMd)) hcut
  have hcard : Nat.card {R : Draw k J I // badCompletion A H row col cutoff R} ≤
      Nat.card {R : Draw k J I // bad R} :=
    Nat.card_le_card_of_injective (fun r => ⟨r.val,hsub r.val r.property⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun z : {R // bad R} => z.val) h))
  apply le_trans (Nat.mul_le_mul hcard (Nat.pow_le_pow_right (n := Nat.card k)
    (j := ((Fintype.card I * finrank k S + 1) / 2)) Nat.card_pos (by omega)))
  exact (block_badRank C hsep I).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul S.finrank_le S.finrank_le)))

/-- Case II: the probability that *any* D or filling of the remaining
entries can defeat the rank cutoff is ≤ 2^(d² - 60ps), with d = dim E.
This statement is uniform even for perturbations depending on the draw. -/
theorem caseII_badRank
    {E σ : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
    [FiniteDimensional (ZMod 2) E] [Fintype σ]
    (v w : σ → E →ₗ[ZMod 2] ZMod 2) (u : σ → J → ZMod 2)
    (hv : 15 * Fintype.card σ ≤ 100 * finrank (ZMod 2) (range (diffLabels v w)))
    (hu : 99 * Fintype.card σ ≤ 100 * finrank (ZMod 2) (range (combineLabels u)))
    (hs : 50 ≤ Fintype.card σ)
    (row col : I → T) (hsize : 2000 * Fintype.card J ≤ Fintype.card I) :
    Nat.card {R : Draw (ZMod 2) J I //
      badCompletion (slotForms v w u) (commonSlot w) row col
        (60 * Fintype.card J * Fintype.card σ) R} *
      2 ^ (60 * Fintype.card J * Fintype.card σ) ≤
      2 ^ (finrank (ZMod 2) E * finrank (ZMod 2) E) * Nat.card (Draw (ZMod 2) J I) := by
  obtain ⟨S,hiso,hsep,hS⟩ := binary_projection v w u hv hu hs
  have hcut : 2 * (60 * Fintype.card J * Fintype.card σ) ≤
      Fintype.card I * finrank (ZMod 2) S := by
    apply le_trans _ (Nat.mul_le_mul_right _ hsize)
    linarith only [Nat.mul_le_mul_left (20 * Fintype.card J) hS]
  have h := badCompletion_count (slotForms v w u) (commonSlot w) S hiso hsep row col _ hcut
  rw [Nat.card_zmod] at h
  exact h

end
end GP.Nonlinear
