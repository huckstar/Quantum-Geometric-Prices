import GeometricPriceLean.IQPSeedReduction
import GeometricPriceLean.IQPThresholdModel

/-! The best finite-mixture error lower-bounds the error under any
input-independent probability law on seeds with measurable output events. -/
noncomputable section
namespace GP.Seeds
open GP.Cubic GP.Paths GP.Adaptive MeasureTheory Finset
open scoped Classical BigOperators

variable {m d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem best_le (a : ∀ m, Site m → Bit) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (t : Ω → Strategy Bit (Tape m) (Site m))
    (ht : ∀ r, Greedy.Coordinates (t r))
    (hd : ∀ r X, (Greedy.seen (t r) X).card + d ≤ m.choose 3)
    (hmeas : ∀ X y, MeasurableSet {r | (t r).output X = y}) :
    Sharp.best a m d ≤
      𝔼 X, Cells.tv (Single.law (a m) X) (fun y => μ.real {r | (t r).output X = y}) := by
  obtain ⟨Γ,inst,ν,s,hν,hn,hs,hb,he⟩ := reduce μ t ht hd hmeas
  letI := inst
  let q : Sharp.Sampler m := ⟨Γ,inst,ν,s,hν,hn,hs⟩
  have hc : d + Sharp.reads m q ≤ m.choose 3 := (Sharp.cost_iff q).mpr hb
  have hl : BddBelow (Threshold.eligibleErrors Sharp.reads (Sharp.err a) m d) := by
    refine ⟨0,?_⟩
    rintro _ ⟨r,_,rfl⟩
    exact Sharp.error_nonneg (a m) r
  have hq : Sharp.best a m d ≤ Sharp.error (a m) q := csInf_le hl ⟨q,hc,rfl⟩
  refine hq.trans_eq ?_
  change (𝔼 X, Cells.tv (Single.law (a m) X) (Lower.law ν s X)) = _
  refine expect_congr rfl fun X _ => ?_
  exact congrArg (Cells.tv (Single.law (a m) X)) (funext (he X))

end GP.Seeds
