import NL.Block

/-!
# Isotropic projection and rank of the restricted testing family

Choose a subspace *before* the random core forms are chosen, by maximizing an
isotropic submodule inside a complement of the common diagonal kernel.
This removes an arbitrary adversarial offset matrix from all projected blocks.
-/

namespace GP.Nonlinear
open Module LinearMap
open scoped Classical
noncomputable section

variable {k V W U : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]
  {J I : Type*}

/-- Sylvester's lower bound, stated for linear maps. -/
theorem compose_rank_lower [FiniteDimensional k V] [FiniteDimensional k W]
    (f : V →ₗ[k] W) (g : W →ₗ[k] U) :
    finrank k (range f) + finrank k (range g) ≤
       finrank k (range (g.comp f)) + finrank k W := by
  let h := g.domRestrict (range f)
  have hk : finrank k (ker h) ≤ finrank k (ker g) := by
    let e : ker h →ₗ[k] ker g :=
      ((range f).subtype.comp (ker h).subtype).codRestrict (ker g) (fun x => x.property)
    apply LinearMap.finrank_le_finrank_of_injective (f := e)
    intro x y hxy
    have h₀ := congrArg (fun z : ker g => z.val) hxy
    exact Subtype.ext (Subtype.ext h₀)
  have hr : range h = range (g.comp f) := by
    change range (g.comp (range f).subtype) = _
    rw [range_comp, range_comp, Submodule.range_subtype]
  have hnull := h.finrank_range_add_finrank_ker
  rw [hr] at hnull
  have hg := g.finrank_range_add_finrank_ker
  omega

/-- Restrict both arguments of a bilinear form. -/
def restrictForm (H : V →ₗ[k] V →ₗ[k] k) (S : Submodule k V) :
    S →ₗ[k] S →ₗ[k] k :=
  (LinearMap.lcomp k k S.subtype).comp (H.comp S.subtype)

theorem exists_isotropic_in [Finite V] [FiniteDimensional k V]
    (H : V →ₗ[k] V →ₗ[k] k) (hSymm : ∀ x y, H x y = H y x)
    (d : V →ₗ[k] k) (hd : ∀ x, d x = H x x) (Y : Submodule k V) :
    ∃ S : Submodule k V, S ≤ Y ∧ (∀ x ∈ S, ∀ y ∈ S, H x y = 0) ∧
       finrank k Y ≤ 2 * finrank k S + 1 := by
  letI : Finite (Submodule k V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  let P := {S : Submodule k V | S ≤ Y ∧ ∀ x ∈ S, ∀ y ∈ S, H x y = 0}
  have hnon : P.Nonempty := ⟨⊥, bot_le, by simp⟩
  obtain ⟨S, ⟨hSY,hS⟩, hmax⟩ := (Set.toFinite P).exists_maximal_wrt id _ hnon
  refine ⟨S,hSY,hS,?_⟩
  let T : Y →ₗ[k] k × (S →ₗ[k] k) :=
    (d.prod ((LinearMap.lcomp k k S.subtype).comp H)).domRestrict Y
  have hsub : ∀ z : Y, z ∈ ker T → z.val ∈ S := by
    intro z hz
    have he : T z = 0 := hz
    have hzz : H z.val z.val = 0 := (hd z.val).symm.trans (congrArg Prod.fst he)
    have hzx : ∀ x ∈ S, H z.val x = 0 := by
      intro x hx
      exact LinearMap.congr_fun (congrArg Prod.snd he) (⟨x,hx⟩ : S)
    let S' := S ⊔ Submodule.span k {z.val}
    have h' : S' ∈ P := by
      refine ⟨sup_le hSY (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr z.property)), ?_⟩
      intro x hx y hy
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp ht
      have hu' : H u z.val = 0 := (hSymm u z.val).trans (hzx u hu)
      simp [map_add, map_smul, hS u hu w hw, hu', hzx w hw, hzz]
    have heq : S = S' := hmax S' h' le_sup_left
    exact (show S' ≤ S from heq.ge)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z.val))
  have hker : finrank k (ker T) ≤ finrank k S := by
    let e : ker T →ₗ[k] S :=
      (Y.subtype.comp (ker T).subtype).codRestrict S (fun x => hsub x.val x.property)
    apply LinearMap.finrank_le_finrank_of_injective (f := e)
    intro x y he
    have h₀ := congrArg (fun z : S => z.val) he
    exact Subtype.ext (Subtype.ext h₀)
  have hr : finrank k (range T) ≤ 1 + finrank k S := by
    have h := (range T).finrank_le
    rw [Module.finrank_prod, Module.finrank_linearMap k k S k, finrank_self, mul_one] at h
    exact h
  have h := T.finrank_range_add_finrank_ker
  omega

/-- The diagonal tuple is the composition of the difference map and the
label map. Only their ranks, and not any random matrix, are needed here. -/
theorem projection_general [Finite V] [FiniteDimensional k V] [FiniteDimensional k W]
    (H : V →ₗ[k] V →ₗ[k] k) (hSymm : ∀ x y, H x y = H y x)
    (d : V →ₗ[k] k) (hd : ∀ x, d x = H x x)
    (A : Forms k V J) (f : V →ₗ[k] W) (g : W →ₗ[k] (J → k))
    (hdiag : ∀ x j, A j x x = g (f x) j) :
    ∃ S : Submodule k V, (∀ x ∈ S, ∀ y ∈ S, H x y = 0) ∧
       Separates (fun j => restrictForm (A j) S) ∧
       finrank k (range f) + finrank k (range g) ≤ finrank k W + 2 * finrank k S + 1 := by
  let T := g.comp f
  obtain ⟨Y,hY⟩ := (ker T).exists_isCompl
  obtain ⟨S,hSY,hiso,hdim⟩ := exists_isotropic_in H hSymm d hd Y
  refine ⟨S,hiso,?_,?_⟩
  · intro x hx
    have hxker : x.val ∈ ker T := by
      apply LinearMap.mem_ker.mpr
      funext j
      exact (hdiag x.val j).symm.trans (hx j)
    exact Subtype.ext (Submodule.disjoint_def.mp hY.disjoint x.val hxker (hSY x.property))
  · have he := Submodule.finrank_add_eq_of_isCompl hY
    have hr := T.finrank_range_add_finrank_ker
    have hcomp := compose_rank_lower f g
    change finrank k (range f) + finrank k (range g) ≤ finrank k (range T) + _ at hcomp
    omega

/-- Outer product of a linear form with itself. -/
def squareForm (w : V →ₗ[k] k) : V →ₗ[k] V →ₗ[k] k :=
  w.smulRight w

private theorem z2_self (x : ZMod 2) : x * x = x :=
  (by decide : ∀ a : ZMod 2, a * a = a) x

section Binary
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
  {σ : Type*} [Fintype σ]

/-- v and w represent the slot pairs of the generator matrix as covectors. -/
def diffLabels (v w : σ → E →ₗ[ZMod 2] ZMod 2) :
    E →ₗ[ZMod 2] (σ → ZMod 2) :=
  LinearMap.pi fun i => v i + w i

def combineLabels (u : σ → J → ZMod 2) :
    (σ → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) u

def commonSlot (w : σ → E →ₗ[ZMod 2] ZMod 2) :
    E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 :=
  ∑ i, squareForm (w i)

def slotForms (v w : σ → E →ₗ[ZMod 2] ZMod 2) (u : σ → J → ZMod 2) :
    Forms (ZMod 2) E J :=
  fun j => ∑ i, u i j • (squareForm (v i) + squareForm (w i))

theorem binary_projection [Finite E] [FiniteDimensional (ZMod 2) E]
    (v w : σ → E →ₗ[ZMod 2] ZMod 2) (u : σ → J → ZMod 2)
    (hv : 15 * Fintype.card σ ≤ 100 * finrank (ZMod 2) (range (diffLabels v w)))
    (hu : 99 * Fintype.card σ ≤ 100 * finrank (ZMod 2) (range (combineLabels u)))
    (hs : 50 ≤ Fintype.card σ) :
    ∃ S : Submodule (ZMod 2) E, (∀ x ∈ S, ∀ y ∈ S, commonSlot w x y = 0) ∧
      Separates (fun j => restrictForm (slotForms v w u j) S) ∧
      6 * Fintype.card σ ≤ 100 * finrank (ZMod 2) S := by
  have hSymm : ∀ x y, commonSlot w x y = commonSlot w y x := by
    intro x y
    simp only [commonSlot, LinearMap.sum_apply, squareForm, LinearMap.smulRight_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hd : ∀ x, (∑ i, w i) x = commonSlot w x x := by
    intro x
    simp only [commonSlot, LinearMap.sum_apply, LinearMap.smul_apply, squareForm, LinearMap.smulRight_apply, smul_eq_mul,
      z2_self]
  have hdiag : ∀ x j, slotForms v w u j x x = combineLabels u (diffLabels v w x) j := by
    intro x j
    simp only [slotForms, squareForm, combineLabels, diffLabels, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply, smul_eq_mul,
      z2_self, Fintype.linearCombination_apply, Finset.sum_apply, LinearMap.pi_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  obtain ⟨S,h₁,h₂,h₃⟩ := projection_general (commonSlot w) hSymm (∑ i, w i) hd
    (slotForms v w u) (diffLabels v w) (combineLabels u) hdiag
  refine ⟨S,h₁,h₂,?_⟩
  rw [Module.finrank_pi] at h₃
  omega

end Binary
end
end GP.Nonlinear
