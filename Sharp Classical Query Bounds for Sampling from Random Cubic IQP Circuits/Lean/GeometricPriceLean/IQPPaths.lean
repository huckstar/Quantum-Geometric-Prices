import GeometricPriceLean.IQPAdaptive
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# From Walsh and phase layers to the conditional moment identity

We write the last transition first. Each layer has a public real matrix
and a diagonal character depending linearly on the coefficient tape.
The initial vector is measured in scaled amplitude units. It is identically
one after the first Walsh transform of the all-zero state.
-/
namespace GP.Paths
open Finset Module GP.Adaptive
noncomputable section

abbrev Bit := ZMod 2

theorem sign_add (a b : Bit) : paritySign (a+b) = paritySign a * paritySign b := by
  by_cases h : b = 0
  · simp [h, paritySign]
  · rw [paritySign_flip a b h, show paritySign b = -1 from if_neg h, mul_neg_one]

theorem sign_prod {ι : Type*} (s : Finset ι) (f : ι → Bit) :
    ∏ i ∈ s, paritySign (f i) = paritySign (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [paritySign]
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, sign_add]

theorem sign_sq (x : Bit) : paritySign x ^ 2 = 1 := by
  unfold paritySign
  split <;> norm_num

variable {E S : Type} [AddCommGroup E] [Module Bit E]

/-- General phase and transition. No unitarity is required for the expansion. -/
structure Layer (E S : Type) [AddCommGroup E] [Module Bit E] where
  mat : S → S → ℝ
  phase : S → Dual Bit E

variable [Fintype S]

def run (init : S → ℝ) (X : E) : List (Layer E S) → S → ℝ
  | [], y => init y
  | l :: ls, y => ∑ x, l.mat y x * paritySign (l.phase x X) * run init X ls x

abbrev Route (ls : List (Layer E S)) := Fin ls.length → S

def weight (init : S → ℝ) : (ls : List (Layer E S)) → S → Route ls → ℝ
  | [], y, _ => init y
  | l :: ls, y, p => l.mat y (p (0 : Fin (ls.length+1))) * weight init ls (p (0 : Fin (ls.length+1))) (Fin.tail p)

def frequency : (ls : List (Layer E S)) → Route ls → Dual Bit E
  | [], _ => 0
  | l :: ls, p => l.phase (p (0 : Fin (ls.length+1))) + frequency ls (Fin.tail p)

/-- Exact path expansion. The frequencies are computed from the layer operators. -/
theorem run_eq (init : S → ℝ) (X : E) (ls : List (Layer E S)) (y : S) :
    run init X ls y =
    ∑ p : Route ls, weight init ls y p * paritySign (frequency ls p X) := by
  induction ls generalizing y with
  | nil =>
    have hu : Fintype.card (Route ([] : List (Layer E S))) = 1 := by simp [Route, Fintype.card_fun]
    simp [run, weight, frequency, paritySign, hu]
  | cons l ls ih =>
    let e : S × Route ls ≃ Route (l::ls) := Fin.consEquiv (fun _ => S)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, run]
    apply Fintype.sum_congr
    intro x
    rw [ih, Finset.mul_sum]
    apply Fintype.sum_congr
    intro p
    change _ = weight init (l::ls) y (Fin.cons x p) *
      paritySign (frequency (l::ls) (Fin.cons x p) X)
    rw [weight, frequency]
    simp only [Fin.cons_zero, Fin.tail_cons, LinearMap.add_apply, sign_add]
    ring

abbrev Routes (ls : List (Layer E S)) (n : ℕ) := Fin n → Route ls

def joint (ls : List (Layer E S)) {n : ℕ} (p : Routes ls n) :=
  ∑ i, frequency ls (p i)

def coeff (init : S → ℝ) (ls : List (Layer E S)) (y : S) {n : ℕ}
    (p : Routes ls n) := ∏ i, weight init ls y (p i)

theorem powers (init : S → ℝ) (X : E) (ls : List (Layer E S)) (y : S) (n : ℕ) :
    run init X ls y ^ n =
    ∑ p : Routes ls n, coeff init ls y p * paritySign (joint ls p X) := by
  rw [run_eq, Fintype.sum_pow]
  apply Fintype.sum_congr
  intro p
  rw [Finset.prod_mul_distrib, sign_prod, joint, LinearMap.sum_apply]
  rfl

variable [FiniteDimensional Bit E] [Fintype E]
open scoped Classical

/-- Eq. (G2) for any grouping of paths, including groupings with shared
inactive labels. The retained groups are defined by existence of a
representative whose joint frequency is determined on the actual leaf. -/
theorem conditional_groups {Y K : Type} [Fintype K] [DecidableEq K]
    (t : Strategy Bit E Y) (x : E) (init : S → ℝ) (ls : List (Layer E S))
    (y : S) (n : ℕ) (key : Routes ls n → K) :
    (∑ z ∈ t.cell x, run init z ls y ^ n) / (t.cell x).card =
      (∑ z ∈ t.cell x, ∑ k ∈ (univ.filter (fun p : Routes ls n =>
        joint ls p ∈ t.space x)).image key,
          ∑ p : Routes ls n with key p = k,
            coeff init ls y p * paritySign (joint ls p z)) / (t.cell x).card := by
  classical
  let keep := (univ.filter (fun p : Routes ls n => joint ls p ∈ t.space x)).image key
  let ps := univ.filter (fun p : Routes ls n => key p ∈ keep)
  simp_rw [powers]
  refine (t.retain_path_groups x univ ps (joint ls) (coeff init ls y)
    (subset_univ _) ?_).trans ?_
  · intro p _ hp
    exact mem_filter.mpr ⟨mem_univ _, mem_image_of_mem key
      (mem_filter.mpr ⟨mem_univ _, hp⟩)⟩
  · congr 1
    apply sum_congr rfl
    intro z _
    rw [← sum_fiberwise ps key]
    have aux (k : K) (hk : k ∈ keep) :
        ps.filter (fun p => key p = k) = univ.filter (fun p => key p = k) := by
      ext p
      simp only [ps, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hk,h⟩⟩
    symm
    refine (sum_congr (s₁ := keep) (s₂ := keep) rfl
      (fun k hk => congrArg (fun T : Finset (Routes ls n) =>
      ∑ p ∈ T, coeff init ls y p * paritySign (joint ls p z)) (aux k hk).symm)).trans ?_
    apply sum_subset (subset_univ keep)
    intro k _ h
    apply sum_eq_zero
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    exact (h (hk ▸ (mem_filter.mp hp).2)).elim

end
end GP.Paths
