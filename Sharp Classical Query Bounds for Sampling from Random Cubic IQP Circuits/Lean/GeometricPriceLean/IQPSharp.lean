import GeometricPriceLean.IQPDualTest
import GeometricPriceLean.IQPThresholdResult
import GeometricPriceLean.IQPSeedCorollary

/-!
# The first sharp threshold for sampling the random cubic IQP law

All public sign tables are allowed. There are no auxiliary Gaussian,
combinatorial, sampler or test hypotheses in the endpoint theorems.
The optimum charges the maximum number of distinct probes in a run.
-/
noncomputable section
namespace GP.Sharp
open GP.Cubic GP.Paths GP.Adaptive GP.Threshold Filter Finset Asymptotics
open MeasureTheory
open scoped BigOperators

variable {δ : ℝ}

/-- For every strictly admissible tolerance, the bracketing constants
can be chosen independently of the public signs. -/
theorem full_window (hd : 0 < δ) (hlt : δ < Variation.deltaQuarter Target.law) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop, ∀ a : ∀ m, Site m → Bit,
      lower (h m) C ≤ dOpt a δ m ∧ dOpt a δ m < upper (h m) C :=
  window DualTest.test hd hlt

/-- The two asymptotic formulas in Eq. (sharp) of Theorem 1. -/
theorem threshold (hd : 0 < δ) (hlt : δ < Variation.deltaQuarter Target.law)
    (a : ∀ m, Site m → Bit) :
    ((fun m => (dOpt a δ m : ℝ) - H m ^ 3 / 6) =O[atTop] (fun m => h m ^ 2)) ∧
    ((fun m => (dOpt a δ m : ℝ) - (h m ^ 3 / 6 + h m ^ 2 * Real.logb 2 (h m) / 2))
      =O[atTop] (fun m => h m ^ 2)) :=
  sharp_below DualTest.test hd hlt a

/-- The upper endpoint applies to any independent random seed law, with
the same error gap. Only the output events need to be measurable. -/
theorem arbitrary_coins (hd : 0 < δ) (hlt : δ < Variation.deltaQuarter Target.law) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop, ∀ a : Site m → Bit,
      (∃ s : Sampler m, lower (h m) C + reads m s ≤ m.choose 3 ∧ error a s ≤ δ) ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (t : Ω → Strategy Bit (Tape m) (Site m)), (∀ r, Greedy.Coordinates (t r)) →
      (∀ r X, (Greedy.seen (t r) X).card + upper (h m) C ≤ m.choose 3) →
      (∀ X y, MeasurableSet {r | (t r).output X = y}) →
      (Variation.deltaQuarter Target.law + δ)/2 ≤
        𝔼 X, Cells.tv (Single.law a X) (fun y => μ.real {r | (t r).output X = y}) := by
  obtain ⟨C₀,h₀,hb⟩ := brackets DualTest.test hd hlt
  refine ⟨C₀,h₀,?_⟩
  intro C hC
  filter_upwards [hb C hC] with m hm
  intro a
  refine ⟨(hm a).1,?_⟩
  intro Ω _ μ _ t ht hbudget hmeas
  obtain ⟨Γ,inst,ν,s,hν,hn,hs,hb',he⟩ := Seeds.reduce μ t ht hbudget hmeas
  letI := inst
  let r : Sampler m := ⟨Γ,inst,ν,s,hν,hn,hs⟩
  refine ((hm a).2 r ((cost_iff r).mpr hb')).trans_eq ?_
  change (𝔼 X, Cells.tv (Single.law a X) (Lower.law ν s X)) = _
  exact expect_congr rfl fun X _ => congrArg (Cells.tv (Single.law a X)) (funext (he X))

end GP.Sharp
