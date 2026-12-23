import NL.SpectralWalsh
import NL.Cubic

/-! The test of one offset.  Variables x have n coordinates and the
averaging label u has p. We use an unnormalised sum on the pair of slots,
so the normalization of a fixed label is exactly 2^n. -/
namespace GP.Nonlinear
open Finset
noncomputable section
abbrev Slot (s : ℕ) := Fin s × Bool
abbrev Rows (n s : ℕ) := Fin n → Slot s → ZMod 2
abbrev Core (n p : ℕ) := Fin p → CDir n → ZMod 2
abbrev PairQ (n : ℕ) := Bool → CDir n → ZMod 2
abbrev Weight (n p : ℕ) := CDir p → CDir n → ℝ
abbrev Offset (n : ℕ) := (Fin n × Fin n) → ZMod 2
variable {n p s : ℕ}

def quadVal (A : Offset n) (x : CDir n) : ZMod 2 :=
  ∑ ij, A ij * (x ij.1 * x ij.2)

def offDiag (A : Offset n) : Offset n := fun ij => if ij.1 = ij.2 then 0 else A ij

def pairPhase (M : Core n p) (P : PairQ n) (u : CDir p) (b : Bool) (x : CDir n) : ZMod 2 :=
  P b x + ∑ j, u j * M j x

def rowPhase (M : Core n p) (P : PairQ n) (u : Fin s → CDir p) (X : Rows n s) : ZMod 2 :=
  ∑ i : Slot s, pairPhase M P (u i.1) i.2 (fun r => X r i)

def rowWeight (W : Weight n p) (u : Fin s → CDir p) (X : Rows n s) : ℝ :=
  ∏ i : Slot s, W (u i.1) (fun r => X r i)

def rowIntegrand (M : Core n p) (P : PairQ n) (W : Weight n p) (u : Fin s → CDir p)
    (X : Rows n s) : ℝ :=
  rowWeight W u X * walSign (rowPhase M P u X)

def probeK (M : Core n p) (P : PairQ n) (W : Weight n p) (A : Offset n) : ℝ :=
  uavg fun u : CDir p =>
    (∏ b : Bool, ∑ x : CDir n, W u x * walSign (pairPhase M P u b x + quadVal A x)) /
      (2:ℝ)^n

end
end GP.Nonlinear
