import GeometricPriceLean.IQPSingle

/-! Input completion after omitting all triples containing a selected pair. -/
noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Paths Finset
open scoped Classical
variable {m : ℕ}

def known (P : Finset (Fin m)) : Finset (Triple m) :=
  univ.filter (fun e => ¬ P ⊆ e.val)

def complete (P : Finset (Fin m)) (X : Tape m) : Tape m :=
  fun e => if e ∈ known P then X e else 0

end GP.Plateau
