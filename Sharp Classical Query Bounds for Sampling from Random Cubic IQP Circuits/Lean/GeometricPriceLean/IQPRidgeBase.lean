import GeometricPriceLean.IQPPisier
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Averaging a one-variable test over a family of linear forms. -/

noncomputable section
namespace GP.Pisier
open scoped BigOperators

def average {ι U : Type} [Fintype ι] [Fintype U] (a : U → Vec ι)
    (c : ℝ) (f : ℝ → ℝ) (z : Vec ι) :=
  𝔼 u, f (c + ∑ i, a u i * z i)

end GP.Pisier
