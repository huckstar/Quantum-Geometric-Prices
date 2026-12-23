import NL.Masks
import NL.BlockCases

namespace GP.Nonlinear
noncomputable section
variable {n p : ℕ}

/-- A potentially signed combination of binary characters. -/
def WeightExpansion (W : Weight n p) : Prop :=
  ∀ a : CDir p,
    ∃ (c : CDir (2*p) → ℝ) (l : CDir (2*p) → CDir n →ₗ[ZMod 2] ZMod 2),
      (∑ t, |c t|) ≤ (2:ℝ)^p ∧ ∀ x, W a x = ∑ t, c t * walSign (l t x)

/-- The matrix rows indicate the output index of the linear map.
The input of the first slot of the polar form is multiplied by this matrix. -/
def HasPolar (q : CDir n → ZMod 2) (D : Fin n → Fin n → ZMod 2) : Prop :=
  ∀ x y, q (x+y) - q x - q y + q 0 = ∑ i, ∑ r, D i r * x r * y i

def CorePolar (M : Core n p) (A : Draw (ZMod 2) (Fin p) (Fin n)) : Prop :=
  ∀ j, HasPolar (M j) (fun i r => A i (j,r))

def PairPolar (P : PairQ n) (E D : Fin n → Fin n → ZMod 2) : Prop :=
  HasPolar (P false) E ∧ HasPolar (P true) (E + D)

end
end GP.Nonlinear
