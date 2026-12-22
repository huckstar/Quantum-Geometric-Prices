import Mathlib.Probability.Distributions.Gaussian

/-! Gaussian regression of one positive weight on a known cell of mass 3/4. -/
noncomputable section
namespace GP.Plateau
open MeasureTheory ProbabilityTheory

def α : ℝ := Real.sqrt (3/4)

def F (g : ℝ → ℝ) (z : ℝ) := ∫ w, g (α*z+w/2) ∂gaussianReal 0 1

def Tilt (g : ℝ → ℝ) : Prop :=
  (∀ x, 0 < g x) ∧ (∫ x, g x ∂gaussianReal 0 1) = 1 ∧
    (∃ L : ℝ, 0 < L ∧ (∀ x, g x ≤ L) ∧ ∀ x y, |g x-g y| ≤ L*|x-y|)

end GP.Plateau
