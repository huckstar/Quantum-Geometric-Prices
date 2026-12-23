import NL.BlockTail

/-!
# Two cases for the polar matrix

For low rank of the difference columns, restrict to their annihilator.
All random matrices disappear there, whereas the prescribed difference
still contributes a tensor product of high rank. The other case uses
the simultaneous bound of BlockTail.
-/

namespace GP.Nonlinear
open Module LinearMap
open scoped Classical
noncomputable section

variable {k V J I T : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Fintype J] [Fintype T]

/-- The linear map with the displayed rows. -/
def rowLinear (D : T → T → k) : (T → k) →ₗ[k] (T → k) :=
  LinearMap.pi fun i => Fintype.linearCombination k (D i)

def pureBlock (H : V →ₗ[k] V →ₗ[k] k) (D : T → T → k) :
    (T → V) →ₗ[k] (T → V →ₗ[k] k) :=
  blockMap (fun _ : Unit => H) (fun i t => D i t.2)

theorem pureBlock_lower [FiniteDimensional k V] (H : V →ₗ[k] V →ₗ[k] k)
    (D : T → T → k) :
    finrank k (range H) * finrank k (range (rowLinear D)) ≤
      finrank k (range (pureBlock H D)) := by
  let L := range H
  let W := range (rowLinear D)
  letI : Module.Free k L := Module.Free.of_divisionRing k L
  let b := Module.finBasis k L
  let P := Fin (finrank k L)
  let e : (P → W) →ₗ[k] (T → V →ₗ[k] k) := {
    toFun := fun f i => ∑ a : P, (f a).val i • (b a).val
    map_add' := by
      intro f g
      funext i
      simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro c f
      funext i
      simp [Finset.smul_sum, smul_smul]
  }
  have he : Function.Injective e := by
    intro f g h
    funext a
    apply Subtype.ext
    funext i
    apply (Fintype.linearIndependent_iffₛ.mp b.linearIndependent
      (fun p => (f p).val i) (fun p => (g p).val i) _ a)
    apply L.subtype_injective
    simp only [map_sum, map_smul, Submodule.subtype_apply]
    exact congrFun h i
  have hr : range e ≤ range (pureBlock H D) := by
    rintro _ ⟨f,rfl⟩
    change (fun i => ∑ a : P, (f a).val i • (b a).val) ∈ _
    have eq : (fun i => ∑ a : P, (f a).val i • (b a).val) =
        (∑ a : P, fun i => (f a).val i • (b a).val) :=
      by funext i; simp only [Finset.sum_apply]
    rw [eq]
    apply Submodule.sum_mem
    intro a _
    obtain ⟨x,hx⟩ := (f a).property
    obtain ⟨v,hv⟩ := (b a).property
    change rowLinear D x = (f a).val at hx
    change H v = (b a).val at hv
    refine ⟨(fun t => x t • v), ?_⟩
    funext i
    apply LinearMap.ext
    intro y
    rw [← hv, ← hx]
    simp only [pureBlock, block_eval, Fintype.sum_unique, rowLinear, LinearMap.pi_apply,
      Fintype.linearCombination_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [← mul_assoc, mul_comm (D i t)]
  have h := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj he, Module.finrank_pi_fintype k (M := fun _ : P => W),
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  rw [show Fintype.card P = finrank k L by exact Fintype.card_fin _] at h
  exact h

theorem project_to_pure [FiniteDimensional k V]
    (A : Forms k V J) (H : V →ₗ[k] V →ₗ[k] k)
    (S : Submodule k V) (hS : ∀ j, ∀ x ∈ S, ∀ y ∈ S, A j x y = 0)
    (M : Draw k J T) (D : T → T → k) :
    finrank k (range (restrictForm H S)) * finrank k (range (rowLinear D)) ≤
       finrank k (range (fullBlock A H M D)) := by
  let U : (T → V →ₗ[k] k) →ₗ[k] (T → S →ₗ[k] k) :=
    LinearMap.pi fun i => (LinearMap.lcomp k k S.subtype).comp
      (LinearMap.proj (φ := fun _ : T => V →ₗ[k] k) i)
  have hsub : range (pureBlock (restrictForm H S) D) ≤
      (range (fullBlock A H M D)).map U := by
    rintro _ ⟨x,rfl⟩
    let v : T → V := fun t => (x t).val
    refine ⟨fullBlock A H M D v, ⟨v,rfl⟩, ?_⟩
    funext i
    apply LinearMap.ext
    intro y
    change (fullBlock A H M D v i) y.val = _
    simp only [fullBlock, pureBlock, LinearMap.add_apply, Pi.add_apply, block_eval,
      v, hS _ _ (x _).property _ y.property, mul_zero, Finset.sum_const_zero, zero_add]
    rfl
  exact (pureBlock_lower _ _).trans ((Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le U _))

private theorem z2double (x : ZMod 2) : x+x=0 := (by decide : ∀ a : ZMod 2, a+a=0) x

private theorem z2zero {x y : ZMod 2} (h : x+y=0) : x=y :=
  (by decide : ∀ a b : ZMod 2, a+b=0 → a=b) x y h

/-- Rank of the Gram form of a spanning family of functionals. -/
theorem gram_lower {σ : Type*} [Fintype σ] [FiniteDimensional k V]
    (w : σ → V →ₗ[k] k) (hw : Function.Injective (fun x i => w i x)) :
    2 * finrank k V ≤ finrank k (range (∑ i, squareForm (w i))) + Fintype.card σ := by
  let F := LinearMap.pi w
  let Q := Fintype.linearCombination k w
  let L := range Q
  have hf : Function.Injective F := hw
  have hq : finrank k V ≤ finrank k L := by
    let f : V →ₗ[k] L →ₗ[k] k := L.subtype.flip
    have hin : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      apply hw
      funext i
      have hi : w i ∈ L := by
        change w i ∈ range (Fintype.linearCombination k w)
        rw [Fintype.range_linearCombination]
        exact Submodule.subset_span (Set.mem_range_self i)
      change w i x = w i 0
      rw [map_zero]
      exact LinearMap.congr_fun hx (⟨w i,hi⟩ : L)
    letI : Module.Free k L := Module.Free.of_divisionRing k L
    letI : Module.Finite k (L →ₗ[k] k) := Module.Finite.linearMap k k L k
    have hdim := LinearMap.finrank_le_finrank_of_injective hin
    rw [Module.finrank_linearMap k k L k, finrank_self, mul_one] at hdim
    exact hdim
  have hcmp := compose_rank_lower F Q
  have hQF : Q.comp F = ∑ i, squareForm (w i) := by
    apply LinearMap.ext
    intro x
    simp only [Q, F, LinearMap.comp_apply, Fintype.linearCombination_apply, pi_apply,
      LinearMap.sum_apply, squareForm, LinearMap.smulRight_apply]
  rw [hQF, LinearMap.finrank_range_of_inj hf, Module.finrank_pi] at hcmp
  rw [two_mul]
  exact (Nat.add_le_add_left hq _).trans hcmp

section Binary
variable {E σ : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype σ]

theorem caseI_rank
    (v w : σ → E →ₗ[ZMod 2] ZMod 2) (u : σ → J → ZMod 2)
    (hpairs : Function.Injective (fun x => (fun i => v i x, fun i => w i x)))
    (hd : 99 * Fintype.card σ ≤ 100 * finrank (ZMod 2) E)
    (hv : 100 * finrank (ZMod 2) (range (diffLabels v w)) < 15 * Fintype.card σ)
    (M : Draw (ZMod 2) J T) (D : T → T → ZMod 2)
    (hD : 100 * Fintype.card J ≤ finrank (ZMod 2) (range (rowLinear D))) :
    68 * Fintype.card J * Fintype.card σ ≤
      finrank (ZMod 2) (range (fullBlock (slotForms v w u) (commonSlot w) M D)) := by
  let S := ker (diffLabels v w)
  have hpair (x : E) (hx : x ∈ S) (i : σ) : v i x = w i x :=
    z2zero (congrFun (show diffLabels v w x = 0 from hx) i)
  have hS : ∀ j, ∀ x ∈ S, ∀ y ∈ S, slotForms v w u j x y = 0 := by
    intro j x hx y hy
    simp only [slotForms, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      squareForm, smulRight_apply, smul_eq_mul, hpair x hx, hpair y hy, z2double, mul_zero,
      Finset.sum_const_zero]
  let w' := fun i => (w i).domRestrict S
  have hw : Function.Injective (fun x i => w' i x) := by
    intro x y hxy
    apply Subtype.ext
    apply hpairs
    apply Prod.ext
    · funext i
      exact (hpair x.val x.property i).trans
        ((congrFun hxy i).trans (hpair y.val y.property i).symm)
    · exact hxy
  have hH : restrictForm (commonSlot w) S = ∑ i, squareForm (w' i) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change commonSlot w x.val y.val = _
    simp only [commonSlot, LinearMap.sum_apply, squareForm, smulRight_apply, LinearMap.smul_apply,
      w', LinearMap.domRestrict_apply]
  have hg := gram_lower w' hw
  rw [← hH] at hg
  have hk := (diffLabels v w).finrank_range_add_finrank_ker
  change _ + finrank (ZMod 2) S = _ at hk
  have hd' : 68 * Fintype.card σ ≤ 100 * finrank (ZMod 2) (range (restrictForm (commonSlot w) S)) := by
    omega
  apply le_trans _ (project_to_pure _ _ S hS M D)
  apply le_trans _ (Nat.mul_le_mul_left _ hD)
  linarith only [Nat.mul_le_mul_left (Fintype.card J) hd']

/-- Existential quantification over the unknown derivative pair, represented
by D, and all unspecified entries of the masks. -/
def badPolar (A : Forms (ZMod 2) E J) (H : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (row col : I → T) (cutoff : ℕ) (R : Draw (ZMod 2) J I) : Prop :=
  ∃ (M : Draw (ZMod 2) J T) (D : T → T → ZMod 2), drawRestrict row col M = R ∧
    100 * Fintype.card J ≤ finrank (ZMod 2) (range (rowLinear D)) ∧
    finrank (ZMod 2) (range (fullBlock A H M D)) ≤ cutoff

/-- The two-case estimate for one label matrix and generator. The loss
in the denominator is no worse than 2^(d²), independently of T. -/
theorem polar_badRank [Finite E] [Fintype I]
    (v w : σ → E →ₗ[ZMod 2] ZMod 2) (u : σ → J → ZMod 2)
    (hpairs : Function.Injective (fun x => (fun i => v i x, fun i => w i x)))
    (hd : 99 * Fintype.card σ ≤ 100 * finrank (ZMod 2) E)
    (hu : 99 * Fintype.card σ ≤ 100 * finrank (ZMod 2) (range (combineLabels u)))
    (hs : 50 ≤ Fintype.card σ) (hJ : 0 < Fintype.card J)
    (row col : I → T) (hsize : 2000 * Fintype.card J ≤ Fintype.card I) :
    Nat.card {R : Draw (ZMod 2) J I //
      badPolar (slotForms v w u) (commonSlot w) row col
        (60 * Fintype.card J * Fintype.card σ) R} *
      2 ^ (60 * Fintype.card J * Fintype.card σ) ≤
      2 ^ (finrank (ZMod 2) E * finrank (ZMod 2) E) * Nat.card (Draw (ZMod 2) J I) := by
  let cutoff := 60 * Fintype.card J * Fintype.card σ
  let A := slotForms v w u
  let H := commonSlot w
  by_cases hv : 15 * Fintype.card σ ≤ 100 * finrank (ZMod 2) (range (diffLabels v w))
  · have hsub : Nat.card {R // badPolar A H row col cutoff R} ≤
        Nat.card {R // badCompletion A H row col cutoff R} := by
      have impl : ∀ r, badPolar A H row col cutoff r → badCompletion A H row col cutoff r := by
        rintro _ ⟨M,D,h,_,hR⟩
        exact ⟨M,D,h,hR⟩
      exact Nat.card_le_card_of_injective (fun r => ⟨r.val, impl r.val r.property⟩)
        (fun _ _ h => Subtype.ext (congrArg (fun z : {R // badCompletion A H row col cutoff R} =>
          z.val) h))
    exact (Nat.mul_le_mul_right _ hsub).trans (caseII_badRank v w u hv hu hs row col hsize)
  · have no : IsEmpty {R // badPolar A H row col cutoff R} := by
      constructor
      rintro ⟨_,M,D,_,hD,hR⟩
      have h1 := caseI_rank v w u hpairs hd (lt_of_not_ge hv) M D hD
      have gt : cutoff < 68 * Fintype.card J * Fintype.card σ :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide) hJ) (by omega)
      exact (not_le_of_gt gt) (h1.trans hR)
    have hzero : Nat.card {R // badPolar A H row col cutoff R} = 0 :=
      Nat.card_of_isEmpty
    dsimp [A,H,cutoff] at hzero
    rw [hzero,zero_mul]
    exact Nat.zero_le _

end Binary
end
end GP.Nonlinear
