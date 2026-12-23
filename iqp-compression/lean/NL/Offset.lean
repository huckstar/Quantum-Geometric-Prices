import NL.Masks
import NL.Contain

/-! Exact expansion of the random quadratic moment. Both the diagonal
linear cost and the full off-diagonal average are explicit. -/
namespace GP.Nonlinear
open Finset
open scoped Classical
noncomputable section

variable {n p s : ℕ}

def pairing (X : Rows n s) (i : Fin n × Fin n) : ZMod 2 :=
  ∑ t, X i.1 t * X i.2 t

lemma quad_transpose (X : Rows n s) (A : Offset n) :
    (∑ t : Slot s, quadVal A (fun r => X r t)) =
      ∑ i, A i * pairing X i := by
  simp only [quadVal, pairing, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma sign_sum {α : Type*} (t : Finset α) (f : α → ZMod 2) :
    walSign (∑ i ∈ t, f i) = ∏ i ∈ t, walSign (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [walSign_zero]
  | @insert a t ha ih => rw [sum_insert ha, prod_insert ha, walSign_add, ih]

theorem orthogonal_moment (X : Rows n s) :
    uavg (fun A : Offset n => walSign (∑ t : Slot s, quadVal A (fun r => X r t))) =
      if RowsOrthogonal X then 1 else 0 := by
  simp_rw [quad_transpose]
  by_cases h : RowsOrthogonal X
  · rw [if_pos h]
    have hp : ∀ i, pairing X i = 0 := fun i => h _ _
    simp only [hp,mul_zero,sum_const_zero,walSign_zero,uavg_const]
  rw [if_neg h]
  obtain ⟨i,j,hij⟩ : ∃ i j, ∑ t, X i t * X j t ≠ 0 := by
    unfold RowsOrthogonal at h
    push_neg at h
    exact h
  let e : Offset n := Pi.single (i,j) 1
  have he : (∑ k, e k * pairing X k) = 1 := by
    have h1 : pairing X (i,j) = 1 :=
      (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ hij
    simp [e,Pi.single_apply,h1]
  let f (A : Offset n) := walSign (∑ k, A k * pairing X k)
  have hf : (∑ A, f A) = ∑ A, -f A := by
    apply Fintype.sum_equiv (Equiv.addRight e).symm
    intro A
    simp only [f, Equiv.addRight_symm_apply, Pi.add_apply, Pi.neg_apply, add_mul, neg_mul, sum_add_distrib,sum_neg_distrib, he]
    rw [walSign_add, show walSign (-1) = -1 by norm_num [walSign]]
    ring
  rw [sum_neg_distrib] at hf
  change (∑ A, f A) / _ = 0
  exact div_eq_zero_iff.mpr (Or.inl (by linarith))

def swapSlots (n s : ℕ) : (Slot s → CDir n) ≃ Rows n s where
  toFun x r i := x i r
  invFun X i r := X r i
  left_inv _ := rfl
  right_inv _ := rfl

def rawPair (M : Core n p) (P : PairQ n) (W : Weight n p) (A : Offset n) (u : CDir p) :=
  ∏ b : Bool, ∑ x : CDir n, W u x * walSign (pairPhase M P u b x + quadVal A x)

theorem expand_pair (M : Core n p) (P : PairQ n) (W : Weight n p) (A : Offset n)
    (u : Fin s → CDir p) :
    (∏ i, rawPair M P W A (u i)) = ∑ X : Rows n s,
      rowIntegrand M P W u X * walSign (∑ t, quadVal A (fun r => X r t)) := by
  let f (t : Slot s) (x : CDir n) :=
    W (u t.1) x * walSign (pairPhase M P (u t.1) t.2 x + quadVal A x)
  have he : (∏ i, rawPair M P W A (u i)) = ∏ t, ∑ x, f t x := by
    rw [Fintype.prod_prod_type]; rfl
  rw [he,Fintype.prod_sum]
  apply Fintype.sum_equiv (swapSlots n s)
  intro x
  simp only [f,rowIntegrand,rowWeight,rowPhase,walSign_add,prod_mul_distrib,sign_sum,
    swapSlots,Equiv.coe_fn_mk]
  ring

lemma uavg_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uavg (fun a => ∑ b, f a b) = ∑ b, uavg (fun a => f a b) := by
  unfold uavg
  rw [sum_comm]; simp only [div_eq_mul_inv, sum_mul]

theorem offset_expansion (M : Core n p) (P : PairQ n) (W : Weight n p) (s : ℕ) :
    uavg (fun A : Offset n => (probeK M P W A)^s) =
    (∑ u : Fin s → CDir p, ∑ X : Rows n s, if RowsOrthogonal X then rowIntegrand M P W u X else 0)
      / ((2:ℝ)^(n*s) * (2:ℝ)^(p*s)) := by
  have ex (A : Offset n) : (probeK M P W A)^s =
      (∑ u : Fin s → CDir p, ∑ X : Rows n s,
        rowIntegrand M P W u X * walSign (∑ t, quadVal A (fun r => X r t))) /
        ((2:ℝ)^(n*s) * (2:ℝ)^(p*s)) := by
    change ((∑ u, rawPair M P W A u / (2:ℝ)^n) / ↑(Fintype.card (CDir p)))^s = _
    have hd (g : CDir p → ℝ) (c : ℝ) : ∑ i, g i / c = (∑ i, g i) / c := by simp [div_eq_mul_inv, sum_mul]
    rw [hd, div_pow, div_pow, Fintype.sum_pow]
    simp only [expand_pair, pow_mul]
    simp [CDir,ZMod.card,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  simp only [ex,uavg_div,uavg_sum,uavg_mul,orthogonal_moment]
  congr 1
  apply Fintype.sum_congr
  intro u
  apply Fintype.sum_congr
  intro X
  split <;> simp
end
end GP.Nonlinear
