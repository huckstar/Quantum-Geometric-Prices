import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

/-!
# Adaptive linear queries

This file proves finite statements used in the section on path groups surviving
conditioning. The coordinates are layers, each with a space of coefficient
forms E. Projection is represented by padding the deleted coordinates with
zeros. The positive real parameter q is βn in the manuscript.
-/

namespace GP.Adaptive

open Module

section Projection

variable {ι E K : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The subspace of linear forms supported on a specified set of layers. -/
def supported (K : Type*) [Field K] [Module K E] (S : Finset ι) : Submodule K (ι → E) where
  carrier := {x | ∀ i, i ∉ S → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    exact (congrArg₂ (· + ·) (hx i hi) (hy i hi)).trans (zero_add _)
  smul_mem' := by
    intro r x hx i hi
    exact (congrArg (r • ·) (hx i hi)).trans (smul_zero _)

@[simp] theorem mem_supported {x : ι → E} {S : Finset ι} :
    x ∈ supported K S ↔ ∀ i, i ∉ S → x i = 0 := Iff.rfl

variable [DecidableEq ι]

/-- Restrict a form to the complement of J, padding the omitted layers by zero. -/
def dropLayers (K : Type*) [Field K] [Module K E] (J : Finset ι) :
    (ι → E) →ₗ[K] (ι → E) where
  toFun x i := if i ∈ J then 0 else x i
  map_add' x y := by
    funext i
    by_cases h : i ∈ J <;> simp [h]
  map_smul' r x := by
    funext i
    by_cases h : i ∈ J <;> simp [h]

@[simp] theorem dropLayers_apply (J : Finset ι) (x : ι → E) (i : ι) :
    dropLayers K J x i = if i ∈ J then 0 else x i := rfl

theorem ker_dropLayers (J : Finset ι) :
    LinearMap.ker (dropLayers K J : (ι → E) →ₗ[K] (ι → E)) = supported K J := by
  ext x
  rw [LinearMap.mem_ker, mem_supported]
  constructor
  · intro hx i hi
    simpa [hi] using congrFun hx i
  · intro hx
    funext i
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, hx i hi]

/-- Revealing all forms on J adds their entire subspace to the known
span. A frequency belongs to that enlarged span exactly when its restriction
to the remaining layers belongs to the original projected span. -/
theorem mem_revealed_iff (U : Submodule K (ι → E)) (J : Finset ι) (f : ι → E) :
    f ∈ U ⊔ supported K J ↔ dropLayers K J f ∈ U.map (dropLayers K J) := by
  rw [← Submodule.mem_comap, Submodule.comap_map_eq, ker_dropLayers]

/-- Restricting the image to I is equivalent to first restricting the
source to I ∪ J and then projecting. -/
theorem map_supported (U : Submodule K (ι → E)) (I J : Finset ι) :
    (U ⊓ supported K (I ∪ J)).map (dropLayers K J) =
      U.map (dropLayers K J) ⊓ supported K I := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hs⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    intro i hi
    by_cases hj : i ∈ J
    · simp [hj]
    · have hh : i ∉ I ∪ J := by simp [hi, hj]
      simp [hj, (mem_supported.mp hs) i hh]
  · rintro ⟨⟨y, hy, rfl⟩, hs⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    intro i hi
    have hI : i ∉ I := fun h => hi (Finset.mem_union_left _ h)
    have hJ : i ∉ J := fun h => hi (Finset.mem_union_right _ h)
    simpa [hJ] using (mem_supported.mp hs) i hI

variable [Fintype ι] [FiniteDimensional K E]

/-- Rank-nullity for the projected query space. This additive formulation
of the projection identity avoids truncated subtraction on natural numbers. -/
theorem projection_rank (U : Submodule K (ι → E)) (I J : Finset ι) :
    finrank K ↥(U.map (dropLayers K J) ⊓ supported K I) +
      finrank K ↥(U ⊓ supported K J) = finrank K ↥(U ⊓ supported K (I ∪ J)) := by
  let W := U ⊓ supported K (I ∪ J)
  let f : (ι → E) →ₗ[K] (ι → E) := dropLayers K J
  have h := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq W ((LinearMap.ker f).comap W.subtype),
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  have hle : (supported K J : Submodule K (ι → E)) ≤ supported K (I ∪ J) := by
    intro x hx i hi
    exact (mem_supported.mp hx) i (fun hj => hi (Finset.mem_union_right _ hj))
  dsimp only [W, f] at h
  rw [map_supported, ker_dropLayers, inf_assoc, inf_eq_right.mpr hle] at h
  exact h

/-- If the total rank is at most q times one quarter of the number of
layers, some set J of at most that size can be revealed so that in the
projected space every set I of remaining layers has rank at most q |I|. -/
theorem select_layers (U : Submodule K (ι → E)) (q : ℝ) (hq : 0 < q)
    (hbudget : 4 * (finrank K U : ℝ) ≤ q * (Fintype.card ι : ℝ)) :
    ∃ J : Finset ι, 4 * J.card ≤ Fintype.card ι ∧
      ∀ I : Finset ι, Disjoint I J →
        (finrank K ↥(U.map (dropLayers K J) ⊓ supported K I) : ℝ) ≤ q * (I.card : ℝ) := by
  let score (S : Finset ι) := (finrank K ↥(U ⊓ supported K S) : ℝ) - q * S.card
  obtain ⟨J, _, hJ⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  refine ⟨J, ?_, ?_⟩
  · have hz := hJ ∅ (Finset.mem_univ _)
    simp only [score, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero] at hz
    have hnonneg : (0 : ℝ) ≤ (finrank K ↥(U ⊓ supported K (∅ : Finset ι)) : ℝ) :=
      Nat.cast_nonneg _
    have hle : (finrank K ↥(U ⊓ supported K J) : ℝ) ≤ (finrank K U : ℝ) :=
      Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left)
    have hbound : (4 : ℝ) * J.card ≤ Fintype.card ι := by
      apply le_of_mul_le_mul_left _ hq
      linarith only [hz, hnonneg, hle, hbudget]
    exact_mod_cast hbound
  · intro I hdisj
    have hs := hJ (I ∪ J) (Finset.mem_univ _)
    simp only [score, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
      ← projection_rank U I J] at hs
    linarith only [hs]

end Projection

section Transcript

variable {K E Ω : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A fixed random tape turns the adaptive strategy into a tree. The
answer to the current linear query determines the next subtree. -/
inductive Strategy (K E Ω : Type*) [Field K] [AddCommGroup E] [Module K E] where
  | leaf (label : Ω)
  | ask (f : Dual K E) (next : K → Strategy K E Ω)

namespace Strategy

/-- The ordered answers determine the leaf, including when queries repeat. -/
def transcript : Strategy K E Ω → E → List K
  | .leaf _, _ => []
  | .ask f next, x => f x :: (next (f x)).transcript x

def output : Strategy K E Ω → E → Ω
  | .leaf label, _ => label
  | .ask f next, x => (next (f x)).output x

/-- The span on a realized path, with no independence assumption. -/
def space : Strategy K E Ω → E → Submodule K (Dual K E)
  | .leaf _, _ => ⊥
  | .ask f next, x => Submodule.span K {f} ⊔ (next (f x)).space x

theorem output_eq_of_transcript_eq (t : Strategy K E Ω) (x y : E)
    (h : t.transcript y = t.transcript x) : t.output y = t.output x := by
  induction t with
  | leaf label => rfl
  | ask f next ih =>
    simp only [transcript, List.cons.injEq] at h
    rw [output, output, h.1]
    exact ih (f x) (by simpa only [h.1] using h.2)

theorem mem_single_coannihilator (f : Dual K E) (x : E) :
    x ∈ (Submodule.span K {f}).dualCoannihilator ↔ f x = 0 := by
  rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
  simp

/-- A transcript fiber is exactly the affine translate x + Uᗮ, where U
is the query span on the path of x. -/
theorem transcript_iff (t : Strategy K E Ω) (x y : E) :
    t.transcript y = t.transcript x ↔ y - x ∈ (t.space x).dualCoannihilator := by
  induction t with
  | leaf label => simp [transcript, space, Submodule.dualCoannihilator_bot]
  | ask f next ih =>
    simp only [transcript, space, List.cons.injEq, Submodule.dualCoannihilator_sup_eq,
      Submodule.mem_inf, mem_single_coannihilator, map_sub, sub_eq_zero]
    constructor
    · rintro ⟨heq, ht⟩
      rw [heq] at ht
      exact ⟨heq, (ih (f x)).mp ht⟩
    · rintro ⟨heq, hm⟩
      rw [heq]
      exact ⟨rfl, (ih (f x)).mpr hm⟩

variable [Fintype E] [DecidableEq K]

/-- The finite cell of inputs producing the realized transcript at x. -/
def cell (t : Strategy K E Ω) (x : E) : Finset E :=
  Finset.univ.filter fun y => t.transcript y = t.transcript x

theorem mem_cell (t : Strategy K E Ω) (x y : E) :
    y ∈ t.cell x ↔ y - x ∈ (t.space x).dualCoannihilator := by
  simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and, transcript_iff]

theorem cell_nonempty (t : Strategy K E Ω) (x : E) : (t.cell x).Nonempty := by
  exact ⟨x, (t.mem_cell x x).mpr (by simp)⟩

/-- Any translation annihilated by the realized queries permutes the cell. -/
theorem cell_translation (t : Strategy K E Ω) (x y d : E)
    (hd : d ∈ (t.space x).dualCoannihilator) :
    y + d ∈ t.cell x ↔ y ∈ t.cell x := by
  rw [mem_cell, mem_cell, add_sub_right_comm, Submodule.add_mem_iff_left _ hd]

omit [Fintype E] [DecidableEq K] in
/-- A frequency outside the query span admits a direction preserving every recorded
answer but changing the phase. The double-annihilator identity uses
finite dimensionality. -/
theorem exists_direction [FiniteDimensional K E] (t : Strategy K E Ω)
    (x : E) (φ : Dual K E) (hφ : φ ∉ t.space x) :
    ∃ d ∈ (t.space x).dualCoannihilator, φ d ≠ 0 := by
  by_contra! h
  apply hφ
  have hm : φ ∈ (t.space x).dualCoannihilator.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator φ).mpr h
  rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at hm

end Strategy

end Transcript

section Cancellation

/-- The real additive character of the binary field. -/
def paritySign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem paritySign_flip (a b : ZMod 2) (hb : b ≠ 0) :
    paritySign (a + b) = -paritySign a := by
  by_cases ha : a = 0
  · simp [paritySign, ha, hb]
  · have ha1 : a.val = 1 := by
      have hlt := a.val_lt
      have hne := mt (ZMod.val_eq_zero a).mp ha
      omega
    have hb1 : b.val = 1 := by
      have hlt := b.val_lt
      have hne := mt (ZMod.val_eq_zero b).mp hb
      omega
    have hab : a + b = 0 := by
      rw [← ZMod.val_eq_zero, ZMod.val_add, ha1, hb1]
    simp [paritySign, hab, ha]

variable {E Ω : Type*} [AddCommGroup E] [Module (ZMod 2) E]
  [Fintype E] [FiniteDimensional (ZMod 2) E]

namespace Strategy

/-- A character outside the realized query span has zero sum on the
actual leaf of the adaptive tree. -/
theorem character_cancellation (t : Strategy (ZMod 2) E Ω)
    (x : E) (φ : Dual (ZMod 2) E) (hφ : φ ∉ t.space x) :
    ∑ y ∈ t.cell x, paritySign (φ y) = 0 := by
  obtain ⟨d, hd, hflip⟩ := t.exists_direction x φ hφ
  have h : (∑ y ∈ t.cell x, paritySign (φ y)) =
      ∑ y ∈ t.cell x, -paritySign (φ y) := by
    refine Finset.sum_equiv (Equiv.addRight d) (fun y => (t.cell_translation x y d hd).symm) ?_
    intro y _
    change paritySign (φ y) = -paritySign (φ (y + d))
    rw [map_add, paritySign_flip _ _ hflip, neg_neg]
  rw [Finset.sum_neg_distrib] at h
  linarith only [h]

/-- A finite path expansion has the same conditional mean when we
retain any collection containing all frequencies in the query span.
This allows entire groups to be retained even if some terms in the
retained groups have frequencies outside the span. -/
theorem retain_path_groups {P : Type*} (t : Strategy (ZMod 2) E Ω)
    (x : E) (allPaths kept : Finset P) (freq : P → Dual (ZMod 2) E)
    (weight : P → ℝ) (hsub : kept ⊆ allPaths)
    (hkeep : ∀ p ∈ allPaths, freq p ∈ t.space x → p ∈ kept) :
    (∑ y ∈ t.cell x, ∑ p ∈ allPaths, weight p * paritySign (freq p y)) /
        (t.cell x).card =
      (∑ y ∈ t.cell x, ∑ p ∈ kept, weight p * paritySign (freq p y)) /
        (t.cell x).card := by
  apply congrArg (fun a : ℝ => a / (t.cell x).card)
  rw [Finset.sum_comm, Finset.sum_comm (s := t.cell x)]
  symm
  refine Finset.sum_subset hsub ?_
  intro p hp hnot
  have hfreq : freq p ∉ t.space x := fun h => hnot (hkeep p hp h)
  rw [← Finset.mul_sum, t.character_cancellation x (freq p) hfreq, mul_zero]

end Strategy

end Cancellation

end GP.Adaptive
