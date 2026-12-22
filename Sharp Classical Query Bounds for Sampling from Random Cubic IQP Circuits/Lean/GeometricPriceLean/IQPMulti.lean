import GeometricPriceLean.IQPSingle
import Mathlib.Analysis.Complex.Basic

/-! Revealing a fresh input layer. Vectors are in the paper's scaled
amplitude units. The list of indices is in reverse chronological order. -/
namespace GP.Multi
open GP.Cubic GP.Adaptive GP.Paths GP.Moments Finset
open scoped BigOperators
noncomputable section

variable {m n : ℕ}
abbrev Public (m n : ℕ) := Fin n → Site m → Bit
def pref (a : Public m n) (is : List (Fin n)) (X : Input m n) (y : Site m) :=
  run (fun _ => 1) X (layers a is) y

theorem pref_norm (a : Public m n) (is : List (Fin n)) (X : Input m n) :
    ∑ x, pref a is X x ^ 2 = (Fintype.card (Site m):ℝ) := scaled_norm a X is

theorem pref_cons (a : Public m n) (is : List (Fin n)) (j : Fin n) (X : Input m n)
    (y : Site m) : pref a (j::is) X y =
      sumPhase (fun x => Single.vec (a j) y x * pref a is X x) (X j) := by
  simp only [pref, layers, List.map_cons, run, layer, sumPhase, Single.vec,
    LinearMap.comp_apply, LinearMap.proj_apply]
  exact sum_congr rfl (fun _ _ => by ring)

theorem pref_congr (a : Public m n) (is : List (Fin n)) {X Z : Input m n}
    (h : ∀ i ∈ is, X i = Z i) : pref a is X = pref a is Z := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    funext y
    rw [pref_cons, pref_cons, h j List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

/-- One tape is independent of any function of the other tapes. -/
theorem fresh_avg {K : Type} [AddCommMonoid K] [Module ℚ≥0 K]
    (is : List (Fin n)) (j : Fin n) (hj : j ∉ is)
    (f : Input m n → Tape m → K)
    (hf : ∀ X Z, (∀ i ∈ is, X i = Z i) → f X = f Z) :
    (𝔼 X, f X (X j)) = 𝔼 X : Input m n, 𝔼 Y : Tape m, f X Y := by
  calc
    _ = 𝔼 U : Tape m, 𝔼 X : Input m n, f X (X j + U) := by
      have eq (U : Tape m) : (𝔼 X : Input m n, f X (X j + U)) = 𝔼 X, f X (X j) := by
        apply Fintype.expect_equiv (Equiv.addRight (Pi.single j U))
        intro X
        have hh : f X = f (X + Pi.single j U) := by
          apply hf
          intro i hi
          simp [Pi.single_eq_of_ne (show i ≠ j by rintro rfl; exact hj hi)]
        simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same]
        rw [hh]
      simp_rw [eq]
      rw [expect_const univ_nonempty]
    _ = _ := by
      rw [expect_comm]
      exact expect_congr rfl fun X _ => Fintype.expect_equiv (Equiv.addLeft (X j))
        _ _ (fun _ => rfl)

theorem fresh (a : Public m n) (is : List (Fin n)) (j : Fin n) (hj : j ∉ is)
    (f : (Site m → ℝ) → ℝ) :
    (𝔼 X, f (pref a (j::is) X)) =
      𝔼 X : Input m n, 𝔼 Y : Tape m,
        f (fun y => sumPhase (fun x => Single.vec (a j) y x * pref a is X x) Y) := by
  have h (X : Input m n) : pref a (j::is) X = fun y =>
      sumPhase (fun x => Single.vec (a j) y x * pref a is X x) (X j) :=
    funext (pref_cons a is j X)
  simp_rw [h]
  exact fresh_avg is j hj
    (fun X Y => f (fun y => sumPhase (fun x => Single.vec (a j) y x * pref a is X x) Y))
    (fun _ _ hh => by dsimp only; rw [pref_congr a is hh])

end
end GP.Multi
