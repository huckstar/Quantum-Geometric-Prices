import GeometricPriceLean.IQPGreedy
import GeometricPriceLean.IQPLower

/-!
# Finite reduction of an arbitrary independent random tape

Group seeds by the complete deterministic output function. The function
space is finite even if there is no common bound on path length, because
both the set of inputs and the set of output labels are finite. Every
class is measurable by the individual output-event assumption. Retain one
original tree per class, preserving the per-run upper bound on reads.
-/
noncomputable section
namespace GP.Seeds
open GP.Cubic GP.Paths GP.Adaptive Finset MeasureTheory
open scoped Classical BigOperators

variable {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem reduce (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : Ω → Strategy Bit (Tape m) (Site m))
    (ht : ∀ r, Greedy.Coordinates (t r))
    (hd : ∀ r X, (Greedy.seen (t r) X).card + d ≤ m.choose 3)
    (hmeas : ∀ X y, MeasurableSet {r | (t r).output X = y}) :
    ∃ (Γ : Type) (_inst : Fintype Γ) (ν : Γ → ℝ)
      (s : Γ → Strategy Bit (Tape m) (Site m)),
      (∀ r, 0 ≤ ν r) ∧ (∑ r, ν r = 1) ∧ (∀ r, Greedy.Coordinates (s r)) ∧
      (∀ r X, (Greedy.seen (s r) X).card + d ≤ m.choose 3) ∧
      (∀ X y, Lower.law ν s X y = μ.real {r | (t r).output X = y}) := by
  let out := fun r => (t r).output
  let Γ := ↥(Set.range out)
  letI : Fintype Γ := Fintype.ofFinite _
  let rep := fun g : Γ => Classical.choose g.property
  let s := fun g : Γ => t (rep g)
  have hs (g : Γ) : (s g).output = g.val := Classical.choose_spec g.property
  let cell := fun g : Γ => {r | out r = g.val}
  let ν := fun g : Γ => μ.real (cell g)
  have hm (g : Γ) : MeasurableSet (cell g) := by
    have h : cell g = ⋂ X, {r | (t r).output X = g.val X} := by
      ext r
      exact ⟨fun hr => Set.mem_iInter.mpr fun X => congrFun hr X,
        fun hr => funext (fun X => Set.mem_iInter.mp hr X)⟩
    rw [h]
    exact MeasurableSet.iInter (fun X => hmeas X _)
  have hpart (W : Finset Γ) : μ.real (⋃ g ∈ W, cell g) = ∑ g ∈ W, ν g := by
    refine measureReal_biUnion_finset ?_ (fun g _ => hm g)
    intro g _ h _ hne
    exact Set.disjoint_left.mpr fun r hg hh => hne (Subtype.ext
      ((show out r = g.val from hg).symm.trans hh))
  refine ⟨Γ,inferInstance,ν,s,fun _ => measureReal_nonneg,?_,
    fun g => ht (rep g),fun g => hd (rep g),?_⟩
  · have hall : (⋃ g ∈ (univ : Finset Γ), cell g) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro r
      exact Set.mem_iUnion₂.mpr ⟨⟨out r,r,rfl⟩,mem_univ _,rfl⟩
    rw [← hpart, hall, measureReal_univ_eq_one]
  · intro X y
    let W := univ.filter (fun g : Γ => (s g).output X = y)
    have he : {r | (t r).output X = y} = ⋃ g ∈ W, cell g := by
      ext r
      constructor
      · intro hr
        let g : Γ := ⟨out r,r,rfl⟩
        exact Set.mem_iUnion₂.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,
          (congrFun (hs g) X).trans hr⟩,rfl⟩
      · intro hr
        obtain ⟨g,hg,hr⟩ := Set.mem_iUnion₂.mp hr
        exact ((congrFun (show out r = g.val from hr) X).trans
          (congrFun (hs g) X).symm).trans (mem_filter.mp hg).2
    rw [he,hpart,Lower.law]
    simp only [W,sum_filter,mul_ite,mul_one,mul_zero]

end GP.Seeds
