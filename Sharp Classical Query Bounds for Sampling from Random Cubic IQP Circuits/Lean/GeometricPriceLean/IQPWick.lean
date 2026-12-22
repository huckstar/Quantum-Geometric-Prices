import GeometricPriceLean.IQPCubic
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact Wick multiplicities. Repeated pair values have to be counted
with their full multiplicity on the normal side of a moment comparison. -/
namespace GP.Wick
open Finset GP.Paths
noncomputable section
variable {S : Type} [DecidableEq S] {n : ℕ}

def cut (p : Fin (n+2) → S) (i : Fin (n+1)) : Fin n → S :=
  fun j => p (i.succAbove j).succ

def mult : (n : ℕ) → (Fin n → S) → ℕ
  | 0, _ => 1
  | 1, _ => 0
  | n+2, p => ∑ i : Fin (n+1), if p i.succ = p 0 then mult n (cut p i) else 0

def gaussian (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1 : ℝ) * v * gaussian v n

def matchCount : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n+2 => (n+1) * matchCount n

theorem mult_le : ∀ (t : ℕ) (p : Fin t → S), mult t p ≤ matchCount t
  | 0, _ => le_rfl
  | 1, _ => le_rfl
  | n+2, p => by
    rw [mult, matchCount]
    refine (sum_le_sum (g := fun _ => matchCount n) ?_).trans_eq ?_
    · intro i _
      split
      · exact mult_le n (cut p i)
      · exact Nat.zero_le _
    · simp

/-- Positive Wick multiplicity forces cancellation of every binary frequency. -/
theorem cancel (f : S → Bit) : ∀ (t : ℕ) (p : Fin t → S), mult t p ≠ 0 →
    ∑ i, f (p i) = 0
  | 0, _, _ => by simp
  | 1, _, h => by exact (h rfl).elim
  | n+2, p, h => by
    rw [mult] at h
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
    by_cases he : p i.succ = p 0
    · rw [if_pos he] at hi
      rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove (fun j => f (p j.succ)) i,
        he, show ∑ j, f (p (i.succAbove j).succ) = 0 from cancel f n (cut p i) hi]
      rw [add_zero, ← two_mul, show (2:Bit)=0 by decide, zero_mul]
    · simp [he] at hi

def simple (p : Fin n → S) := ∀ i, ∃! j, j ≠ i ∧ p j = p i

omit [DecidableEq S] in
theorem simple_cut (p : Fin (n+2) → S) (h : simple p) (i : Fin (n+1))
    (hi : p i.succ = p 0) : simple (cut p i) := by
  intro j
  let k := (i.succAbove j).succ
  have hk : k ≠ i.succ := fun h => i.succAbove_ne j ((Fin.succ_injective _) h)
  have hz : k ≠ 0 := Fin.succ_ne_zero _
  have hne : p k ≠ p 0 := fun hh => hk ((h 0).unique ⟨hz,hh⟩ ⟨Fin.succ_ne_zero _,hi⟩)
  obtain ⟨u,⟨huk,hu⟩,uniq⟩ := h k
  obtain ⟨v,rfl⟩ := (Fin.eq_zero_or_eq_succ u).resolve_left
    (fun hu0 => hne (hu.symm.trans (by rw [hu0])))
  obtain ⟨w,rfl⟩ := (Fin.eq_self_or_eq_succAbove i v).resolve_left
    (fun hvi => hne (hu.symm.trans (by rw [hvi, hi])))
  refine ⟨w, ⟨fun e => huk (by subst w; rfl), hu⟩, ?_⟩
  intro a ha
  have hneq : (i.succAbove a).succ ≠ k := fun e =>
    ha.1 (Fin.succAbove_right_inj.mp (Fin.succ_injective _ e))
  exact Fin.succAbove_right_inj.mp (Fin.succ_injective _ (uniq _ ⟨hneq,ha.2⟩))

theorem simple_mult : ∀ (t : ℕ) (p : Fin t → S), simple p → mult t p = 1
  | 0, _, _ => rfl
  | 1, _, h => by
    obtain ⟨u,hu,_⟩ := h 0
    exact (hu.1 (Subsingleton.elim _ _)).elim
  | n+2, p, h => by
    obtain ⟨j,⟨hj,hp⟩,uniq⟩ := h 0
    obtain ⟨i,rfl⟩ := (Fin.eq_zero_or_eq_succ j).resolve_left hj
    rw [mult, sum_eq_single_of_mem i (mem_univ _)]
    · rw [if_pos hp]
      exact simple_mult n (cut p i) (simple_cut p h i hp)
    · intro a _ hn
      exact if_neg (fun ha => hn (Fin.succ_injective _ (uniq a.succ ⟨Fin.succ_ne_zero _,ha⟩)))

def term (b : S → ℝ) (p : Fin n → S) : ℝ := ∏ i, b (p i)

omit [DecidableEq S] in
theorem term_split (b : S → ℝ) (p : Fin (n+2) → S) (i : Fin (n+1)) :
    term b p = b (p 0) * (b (p i.succ) * term b (cut p i)) := by
  unfold term cut
  rw [Fin.prod_univ_succ, Fin.prod_univ_succAbove (fun j => b (p j.succ)) i]

variable [Fintype S]

theorem pair_sum (b : S → ℝ) (i : Fin (n+1)) :
    (∑ p : Fin (n+2) → S, term b p *
       (if p i.succ = p 0 then (mult n (cut p i):ℝ) else 0)) =
    (∑ x, b x ^ 2) * (∑ p : Fin n → S, term b p * mult n p) := by
  let e : S × (Fin (n+1) → S) ≃ (Fin (n+2) → S) := Fin.consEquiv (fun _ => S)
  let e' : S × (Fin n → S) ≃ (Fin (n+1) → S) := Fin.insertNthEquiv (fun _ => S) i
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  apply Fintype.sum_congr
  intro x
  rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
  have a (y : S) (p : Fin n → S) : (e (x,e' (y,p))) 0 = x := by simp [e, Fin.consEquiv]
  have d (y : S) (p : Fin n → S) : (e (x,e' (y,p))) i.succ = y := by
    change Fin.cons (α := fun _ => S) x (i.insertNth (α := fun _ => S) y p) i.succ = y
    simp
  have c (y : S) (p : Fin n → S) : cut (e (x,e' (y,p))) i = p := by
    funext j
    change Fin.cons (α := fun _ => S) x (i.insertNth (α := fun _ => S) y p) (i.succAbove j).succ = p j
    simp
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro p _
    rw [term_split b _ i, a, d, c, if_pos rfl]
    ring
  · intro y _ h
    apply sum_eq_zero
    intro p _
    rw [a, d, if_neg h, mul_zero]

/-- Summing over every ordered tuple recovers the normal moment recurrence. -/
theorem sum_wick (b : S → ℝ) : ∀ t : ℕ,
    (∑ p : Fin t → S, term b p * mult t p) = gaussian (∑ x, b x ^ 2) t
  | 0 => by simp [term, mult, gaussian]
  | 1 => by simp [mult, gaussian]
  | n+2 => by
    simp only [mult, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [pair_sum b, sum_wick b n]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, gaussian]
    push_cast
    ring

end
end GP.Wick
