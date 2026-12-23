import NL.CubicFourth
import NL.SpectralWalsh

/-! # Exact expansion of the public-phase IQP moments into valid arrays -/

namespace GP.Nonlinear.Rows
open Finset
noncomputable section

variable {n p k : ℕ}

lemma avg_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uavg (fun a => ∑ b, f a b) = ∑ b, uavg (fun a => f a b) := by
  simp only [uavg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

lemma sign_sum {ι : Type*} [Fintype ι] (f : ι → ZMod 2) :
    walSign (∑ i, f i) = ∏ i, walSign (f i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [walSign_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, walSign_add, ih]

lemma char_avg {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] (X : BinaryChar V)
    (x : V) : uavg (X.eval x) = if x = 0 then 1 else 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hx : x = 0
  · subst x
    simp [uavg, BinaryChar.eval, X.zero_l, walSign_zero, hn]
  · rw [if_neg hx, uavg, X.orth x hx, zero_div]

lemma dot_sum {V : Type*} [AddCommGroup V] (X : BinaryChar V) (x : Fin k → V) (y : V) :
    X.dot (∑ i, x i) y = ∑ i, X.dot (x i) y := by
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp [X.zero_l]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, X.add_l, ih]

def inputChar (n p : ℕ) : BinaryChar (CInput n p) where
  dot x y := ∑ t, x t * y t
  add_l x y z := by simp [add_mul, Finset.sum_add_distrib]
  add_r x y z := by simp [mul_add, Finset.sum_add_distrib]
  zero_l y := by simp
  zero_r x := by simp
  sep x hx := by
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra he
      exact hx (funext fun j => by by_contra hn; exact he ⟨j,hn⟩)
    refine ⟨fun i => if i=j then 1 else 0, ?_⟩
    simpa [mul_ite] using hj
  two x := funext fun j => show x j + x j = 0 from (show ∀ z : ZMod 2, z+z=0 by decide) _

def signature (x : Tuple n p k) : CInput n p :=
  fun t => ∑ i, ∏ a ∈ t.val, cCoord (x i) a

def weight (b : CPoint n p → ZMod 2) (x : Tuple n p k) := walSign (∑ i, b (x i))

lemma phase_sum (b : CPoint n p → ZMod 2) (x : Tuple n p k) (X : CInput n p) :
    (∑ i, cubicPhase b X (x i)) = ∑ i, b (x i) +
      (inputChar n p).dot (signature x) X := by
  simp only [cubicPhase, Finset.sum_add_distrib, inputChar, signature]
  rw [Finset.sum_comm (f := fun i t => X t * ∏ a ∈ t.val, cCoord (x i) a)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm _ (X i), Finset.mul_sum]

def signedTerm (b : CPoint n p → ZMod 2) (x : Tuple n p k) (X : CInput n p)
    (y : CPoint n p) : ℝ :=
  ∏ i, walSign (cubicPhase b X (x i)) * (productChar n p).eval (x i) y

lemma signed_factor (b : CPoint n p → ZMod 2) (x : Tuple n p k) (X : CInput n p)
    (y : CPoint n p) :
    signedTerm b x X y =
      (weight b x * (inputChar n p).eval (signature x) X) *
        (productChar n p).eval (∑ i, x i) y := by
  unfold signedTerm
  rw [Finset.prod_mul_distrib, ← sign_sum, phase_sum, walSign_add]
  unfold weight BinaryChar.eval
  rw [dot_sum (productChar n p), sign_sum (fun i => (productChar n p).dot (x i) y)]

lemma avg_signed (b : CPoint n p → ZMod 2) (x : Tuple n p k) [Decidable (Valid x)] :
    uavg (fun X => uavg (signedTerm b x X)) =
      if Valid x then weight b x else 0 := by
  have ht (X : CInput n p) : uavg (signedTerm b x X) =
      (weight b x * (inputChar n p).eval (signature x) X) *
        (if ∑ i, x i = 0 then 1 else 0) := by
    rw [← char_avg (productChar n p), ← uavg_mul]
    exact uavg_congr fun y => signed_factor b x X y
  have hv : Valid x ↔ (∑ i, x i) = 0 ∧ signature x = 0 := by
    unfold Valid
    simp only [funext_iff, signature, Pi.zero_apply]
  simp_rw [ht]
  by_cases hx : ∑ i, x i = 0
  · simp only [if_pos hx, mul_one]
    rw [uavg_mul, char_avg]
    by_cases hs : signature x = 0
    · rw [if_pos hs, if_pos (hv.mpr ⟨hx,hs⟩), mul_one]
    · rw [if_neg hs, if_neg (fun h => hs (hv.mp h).2), mul_zero]
  · simp only [if_neg hx, mul_zero, uavg_const, if_neg (fun h => hx (hv.mp h).1)]

lemma moment_expansion (b : CPoint n p → ZMod 2) (d : ℕ) :
    uavg (fun X : CInput n p => uavg (fun y => (cubicWalsh (cubicPhase b X) y)^d)) =
    (∑ x ∈ survivors n p (2*d), weight b x) / (Fintype.card (CPoint n p) : ℝ)^d := by
  classical
  have he (X : CInput n p) (y : CPoint n p) :
      (cubicWalsh (cubicPhase b X) y)^d =
      (∑ x : Tuple n p (2*d), signedTerm b x X y) / (Fintype.card (CPoint n p) : ℝ)^d := by
    unfold cubicWalsh spectralDensity walRaw
    rw [div_pow, ← pow_mul, Fintype.sum_pow]
    rfl
  simp_rw [he, uavg_div, avg_sum]
  unfold survivors
  rw [Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => avg_signed b x)
end
end GP.Nonlinear.Rows
