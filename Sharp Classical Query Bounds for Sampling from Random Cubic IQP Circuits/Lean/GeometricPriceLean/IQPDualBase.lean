import GeometricPriceLean.IQPTarget
import GeometricPriceLean.IQPNonempty

/-! Densities for the dual formulation of the Gaussian shift test. -/
noncomputable section
namespace GP.DualTest
open MeasureTheory ProbabilityTheory

def p (x : ℝ) := Target.weight x / Variation.Z

def q (c x : ℝ) := gaussianPDFReal c (1/4) x

def Good (f : ℝ → ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x, f x) = 1 ∧
  (∃ L : ℝ, 0 < L ∧ ∀ x y, |f x - f y| ≤ L*|x-y|) ∧ (∀ x, f x ≤ 10)

def Class (f : ℝ → ℝ) : Prop := Good f ∧
  ∃ (Q ν : Measure ℝ), IsProbabilityMeasure Q ∧ IsProbabilityMeasure ν ∧
    Variation.IsMixture Q ν ∧ ∀ s : Set ℝ, MeasurableSet s → Q.real s = ∫ x in s, f x

end GP.DualTest
