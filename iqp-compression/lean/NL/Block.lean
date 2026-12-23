import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# A random block of the polar form

The field, vector space, and index sets need not have specified dimensions.
A block row has independent coefficients indexed by (form, input block).
We count the kernel incidences exactly before applying the first moment bound.
-/

namespace GP.Nonlinear
open Module LinearMap
open scoped Classical
noncomputable section
variable {k : Type*} [Field k]
         {V : Type*} [AddCommGroup V] [Module k V]
         {J I : Type*} [Fintype J] [Fintype I]

abbrev Forms (k V J : Type*) [Field k] [AddCommGroup V] [Module k V] :=
  J → V →ₗ[k] V →ₗ[k] k

/-- The diagonal quadratic evaluations separate zero. -/
def Separates (C : Forms k V J) : Prop :=
  ∀ x : V, (∀ j : J, C j x x = 0) → x = 0

/-- One row of the random block, viewed as a linear map in its random bits. -/
def rowMap (C : Forms k V J) (x : I → V) :
    (J × I → k) →ₗ[k] (V →ₗ[k] k) :=
  Fintype.linearCombination k (fun t : J × I => C t.1 (x t.2))

abbrev Draw (k J I : Type*) := I → J × I → k

/-- The whole random block, viewed as a linear map in the test vector. -/
def blockMap (C : Forms k V J) (R : Draw k J I) :
    (I → V) →ₗ[k] (I → V →ₗ[k] k) where
  toFun x := fun i => rowMap C x (R i)
  map_add' x y := by
    funext i
    simp only [rowMap, Fintype.linearCombination_apply, Pi.add_apply, map_add,
      smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [rowMap, Fintype.linearCombination_apply, Pi.smul_apply, map_smul,
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem eval_mem_rowMap_range (C : Forms k V J) (x : I → V)
    {u : V} (hu : u ∈ Submodule.span k (Set.range x)) (j : J) :
    C j u ∈ range (rowMap C x) := by
  have h : Submodule.span k (Set.range x) ≤ (range (rowMap C x)).comap (C j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change C j (x i) ∈ range (rowMap C x)
    rw [rowMap, Fintype.range_linearCombination]
    exact Submodule.subset_span (Set.mem_range_self (j,i))
  exact h hu

/-- The intersection of the input span and the annihilator of the output span
is zero. This does not require nondegeneracy of any individual form. -/
theorem rowMap_annihilator (C : Forms k V J) (hC : Separates C) (x : I → V)
    {u : V} (hu : u ∈ Submodule.span k (Set.range x))
    (hz : ∀ f ∈ range (rowMap C x), f u = 0) : u = 0 :=
  hC u (fun j => hz _ (eval_mem_rowMap_range C x hu j))

theorem rowMap_dim [FiniteDimensional k V] (C : Forms k V J) (hC : Separates C)
    (x : I → V) :
    finrank k (Submodule.span k (Set.range x)) ≤ finrank k (range (rowMap C x)) := by
  let K := Submodule.span k (Set.range x)
  let L := range (rowMap C x)
  let f : K →ₗ[k] (L →ₗ[k] k) := L.subtype.flip.comp K.subtype
  have h : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    apply Subtype.ext
    apply rowMap_annihilator C hC x u.property
    intro g hg
    exact LinearMap.congr_fun hu (⟨g,hg⟩ : L)
  letI : Module.Free k L := Module.Free.of_divisionRing k L
  letI : Module.Finite k (L →ₗ[k] k) := Module.Finite.linearMap k k L k
  have hdim := LinearMap.finrank_le_finrank_of_injective h
  rw [Module.finrank_linearMap k k L k, finrank_self, mul_one] at hdim
  exact hdim

theorem rowMap_fiber [Finite k] [FiniteDimensional k V] (C : Forms k V J)
    (hC : Separates C) (x : I → V) :
    Nat.card (Submodule.span k (Set.range x)) * Nat.card (ker (rowMap C x)) ≤
      Nat.card (J × I → k) := by
  rw [Module.natCard_eq_pow_finrank (K := k) (V := Submodule.span k (Set.range x)),
    Module.natCard_eq_pow_finrank (K := k) (V := ker (rowMap C x)),
    Module.natCard_eq_pow_finrank (K := k) (V := J × I → k), ← pow_add]
  apply Nat.pow_le_pow_right Nat.card_pos
  exact (Nat.add_le_add_right (rowMap_dim C hC x) _).trans_eq
    (rowMap C x).finrank_range_add_finrank_ker

theorem allRows_card (C : Forms k V J) (x : I → V) :
    Nat.card {R : Draw k J I // blockMap C R x = 0} =
      (Nat.card (ker (rowMap C x))) ^ Nat.card I := by
  rw [← Nat.card_fun]
  refine Nat.card_congr {
    toFun := fun r i => ⟨r.val i, congrFun r.property i⟩
    invFun := fun f => ⟨fun i => (f i).val, funext (fun i => (f i).property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

theorem subspace_count [Finite k] [Finite V] [FiniteDimensional k V] :
    Nat.card (Submodule k V) ≤ Nat.card k ^ (finrank k V * finrank k V) := by
  have hsurj : Function.Surjective (fun f : V →ₗ[k] V => range f) := by
    intro K
    obtain ⟨L,h⟩ := K.exists_isCompl
    refine ⟨K.subtype.comp (K.linearProjOfIsCompl L h), ?_⟩
    simp [LinearMap.range_comp, Submodule.linearProjOfIsCompl_range h]
  letI : Finite (V →ₗ[k] V) := Finite.of_injective
    (fun f : V →ₗ[k] V => (f : V → V)) (fun _ _ h => LinearMap.ext (congrFun h))
  have h := Nat.card_le_card_of_surjective _ hsurj
  rw [Module.natCard_eq_pow_finrank (K := k) (V := V →ₗ[k] V), Module.finrank_linearMap k k V V] at h
  exact h

private theorem countAsSum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {a : α // p a} = ∑ a : α, if p a then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem swapIncidences {α β : Type*} [Fintype α] [Fintype β]
    (p : α → β → Prop) :
    ∑ a, Nat.card {b // p a b} = ∑ b, Nat.card {a // p a b} := by
  classical
  simp_rw [countAsSum]
  exact Finset.sum_comm

private theorem spanFiber_card [Finite V] (K : Submodule k V) :
    Nat.card {x : I → V // Submodule.span k (Set.range x) = K} ≤ (Nat.card K) ^ Nat.card I := by
  let S := {x : I → V // Submodule.span k (Set.range x) = K}
  let f : S → I → K := fun x i => ⟨x.val i, by
    have h₁ : Submodule.span k (Set.range x.val) ≤ K := le_of_eq x.property
    exact h₁ (Submodule.subset_span (Set.mem_range_self i))⟩
  rw [← Nat.card_fun]
  apply Nat.card_le_card_of_injective f
  intro x y h
  apply Subtype.ext
  exact funext fun i => congrArg Subtype.val (congrFun h i)

private theorem weighted_count {α : Type*} [Fintype α] {a : ℕ}
    (g : α → ℕ) (h : ∀ x, Nat.card α * g x ≤ a) :
    ∑ x, g x ≤ a := by
  classical
  by_cases hp : Nonempty α
  · have hpos : 0 < Nat.card α := Nat.card_pos
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => a) fun x _ => h x).trans
    simp [Nat.card_eq_fintype_card]
  · letI : IsEmpty α := not_nonempty_iff.mp hp
    simp

/-- First moment of the random kernel. Multiplying by the size of the
sample space keeps the assertion entirely in natural numbers. -/
theorem block_firstMoment [Fintype k] [Finite V] [FiniteDimensional k V]
    (C : Forms k V J) (hC : Separates C) (I : Type*) [Fintype I] :
    ∑ R : Draw k J I, Nat.card (ker (blockMap C R)) ≤
      Nat.card k ^ (finrank k V * finrank k V) * Nat.card (Draw k J I) := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Finite (Submodule k V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  letI : Fintype (Submodule k V) := Fintype.ofFinite _
  let K : (I → V) → Submodule k V := fun x => Submodule.span k (Set.range x)
  let g : (I → V) → ℕ := fun x => Nat.card {R : Draw k J I // blockMap C R x = 0}
  calc
    _ = ∑ x : I → V, g x := swapIncidences (fun R x => blockMap C R x = 0)
    _ = ∑ L : Submodule k V, ∑ x : {x // K x = L}, g x := (Fintype.sum_fiberwise K g).symm
    _ ≤ ∑ _L : Submodule k V, Nat.card (Draw k J I) := by
      apply Finset.sum_le_sum
      intro L _
      apply weighted_count
      intro x
      dsimp only [g]
      rw [allRows_card]
      have hsub : Nat.card {y // K y = L} ≤ (Nat.card L) ^ Nat.card I := spanFiber_card L
      apply (Nat.mul_le_mul_right _ hsub).trans
      rw [← mul_pow]
      have hdim : Nat.card (K x.val) = Nat.card L :=
        congrArg (fun A : Submodule k V => Nat.card A) x.property
      rw [← hdim]
      unfold Draw
      rw [Nat.card_fun]
      exact Nat.pow_le_pow_left (rowMap_fiber C hC x.val) _
    _ ≤ Nat.card k ^ (finrank k V * finrank k V) * Nat.card (Draw k J I) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (subspace_count (k := k) (V := V))

/-- Counting version of the bad-rank tail bound. It applies over every finite
field. For k = 𝔽₂, l = dim V, b = |I|, divide both sides by
|Draw| · 2^ceil(bl/2) to get a probability at most 2^(l²−ceil(bl/2)). -/
theorem block_badRank [Fintype k] [Finite V] [FiniteDimensional k V]
    (C : Forms k V J) (hC : Separates C) (I : Type*) [Fintype I] :
    Nat.card {R : Draw k J I //
      2 * finrank k (range (blockMap C R)) ≤ Fintype.card I * finrank k V} *
      Nat.card k ^ ((Fintype.card I * finrank k V + 1) / 2) ≤
      Nat.card k ^ (finrank k V * finrank k V) * Nat.card (Draw k J I) := by
  apply le_trans _ (block_firstMoment C hC I)
  rw [countAsSum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro R _
  split_ifs with hr
  · rw [one_mul, Module.natCard_eq_pow_finrank (K := k) (V := ker (blockMap C R))]
    apply Nat.pow_le_pow_right Nat.card_pos
    have heq := (blockMap C R).finrank_range_add_finrank_ker
    rw [Module.finrank_pi_fintype k (M := fun _ : I => V), Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at heq
    omega
  · simp

end
end GP.Nonlinear
