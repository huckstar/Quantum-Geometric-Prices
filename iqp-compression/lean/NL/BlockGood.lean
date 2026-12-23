import NL.BlockConditions
import NL.Contain

namespace GP.Nonlinear
open Module LinearMap
open scoped Classical
noncomputable section
variable {n p : ℕ}

/-- Every large-dimensional containment term with independent-enough labels
admits the stated cancellation, simultaneously over the pair and all weights. -/
def GoodCore (M : Core n p) (s : ℕ) : Prop :=
  ∀ (P : PairQ n) (W : Weight n p) (u : Fin s → CDir p)
    (V : Submodule (ZMod 2) (Slot s → ZMod 2)) (E D : Fin n → Fin n → ZMod 2),
    PairPolar P E D → 100 * p ≤ finrank (ZMod 2) (range (rowLinear D)) →
    WeightExpansion W → 99 * s ≤ 100 * finrank (ZMod 2) (range (combineLabels u)) →
    Isotropic V → 99 * s ≤ 100 * finrank (ZMod 2) V →
    |∑ X : Fin n → V, rowIntegrand M P W u (fun i => (X i).val)| * 2^(28*p*s) ≤
       (2:ℝ)^(n*s)

end
end GP.Nonlinear
