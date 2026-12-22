import GeometricPriceLean.IQPCollision

/-!
# One-layer recurrence for shifted cubic overlaps

The overlap is normalized for amplitudes measured in units of the uniform
amplitude. Its diagonal contribution is the incoming shifted overlap times
the outgoing phase bias. All other terms carry a pair of cubic characters.
-/
namespace GP.Overlap
open Finset GP.Adaptive GP.Paths GP.Cubic
noncomputable section
variable {m : ℕ}

def c (v w : Site m → ℝ) (b : Tape m) : ℝ :=
  ∑ x, v x * w x * paritySign (row (cube x) b) / (Fintype.card (Site m) : ℝ)

def step (v : Site m → ℝ) (a : Site m → Bit) (X : Tape m) (y : Site m) : ℝ :=
  ∑ x, walsh x y * paritySign (a x) * paritySign (row (cube x) X) * v x

def J (e : Tape m) (x z : Site m) : ℝ :=
  ∑ y, walsh x y * walsh z y * paritySign (row (cube y) e)

def left (v : Site m → ℝ) (a : Site m → Bit) (x : Site m) : ℝ :=
  v x * paritySign (a x) / Real.sqrt (Fintype.card (Site m))

def right (w : Site m → ℝ) (a : Site m → Bit) (b : Tape m) (z : Site m) : ℝ :=
  w z * paritySign (a z) * paritySign (row (cube z) b) / Real.sqrt (Fintype.card (Site m))

theorem step_norm (v : Site m → ℝ) (a : Site m → Bit) (X : Tape m) :
    (∑ y, step v a X y ^ 2) = ∑ x, v x ^ 2 := by
  simp only [step, mul_assoc]
  rw [parseval]
  simp only [mul_pow, sign_sq, one_mul]

theorem c_one (b : Tape m) :
    c (fun _ => 1) (fun _ => 1) b = Fibers.singleBias b := by
  simp only [c, one_mul, Fibers.singleBias, Fintype.expect_eq_sum_div_card, sum_div]

theorem c_abs (v w : Site m → ℝ) (b : Tape m)
    (hv : ∑ x, v x ^ 2 = (Fintype.card (Site m) : ℝ))
    (hw : ∑ x, w x ^ 2 = (Fintype.card (Site m) : ℝ)) :
    |c v w b| ≤ 1 := by
  have hn : (0 : ℝ) < Fintype.card (Site m) := by positivity
  rw [c, ← sum_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, (v x ^ 2 + w x ^ 2) / 2 := by
      apply sum_le_sum
      intro x _
      rw [abs_mul, abs_mul, show |paritySign (row (cube x) b)| = 1 by
        unfold paritySign
        split <;> norm_num, mul_one]
      nlinarith [sq_nonneg (|v x| - |w x|), sq_abs (v x), sq_abs (w x)]
    _ = _ := by rw [← sum_div, sum_add_distrib, hv, hw]; ring

theorem left_four (v : Site m → ℝ) (a : Site m → Bit) (x : Site m) :
    |left v a x| ^ 4 = |v x| ^ 4 / (Fintype.card (Site m) : ℝ) ^ 2 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul, sq_abs, sq_abs, left,
    div_pow, mul_pow, sign_sq, mul_one, Real.sq_sqrt (Nat.cast_nonneg _), div_pow]

theorem right_four (w : Site m → ℝ) (a : Site m → Bit) (b : Tape m) (z : Site m) :
    |right w a b z| ^ 4 = |w z| ^ 4 / (Fintype.card (Site m) : ℝ) ^ 2 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, pow_mul, sq_abs, sq_abs, right,
    div_pow, mul_pow, mul_pow, sign_sq, sign_sq, mul_one, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg _), div_pow]

theorem J_diag (e : Tape m) (x : Site m) :
    J e x x = Fibers.singleBias e := by
  rw [J, Fibers.singleBias, Fintype.expect_eq_sum_div_card, sum_div]
  apply sum_congr rfl
  intro y _
  rw [walsh, div_mul_div_comm, ← sq, ← sq, sign_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem J_row_sq (e : Tape m) (x : Site m) :
    (∑ z, J e x z ^ 2) = 1 := by
  have he (z : Site m) : J e x z =
      ∑ y, walsh y z * (walsh x y * paritySign (row (cube y) e)) := by
    apply sum_congr rfl
    intro y _
    have h : walsh y z = walsh z y := by simp [walsh, row_eval, mul_comm]
    rw [h]
    ring
  simp only [he]
  rw [parseval]
  simp only [mul_pow, sign_sq, mul_one]
  simp only [sq, walsh_inner, if_true]

theorem J_sq (e : Tape m) :
    (∑ x, ∑ z, J e x z ^ 2) = (Fintype.card (Site m) : ℝ) := by
  simp [J_row_sq]

theorem J_abs (e : Tape m) (x z : Site m) :
    |J e x z| ≤ 1 := by
  have h : J e x z ^ 2 ≤ 1 := by
    rw [← J_row_sq e x]
    exact single_le_sum (f := fun u => J e x u ^ 2) (fun _ _ => sq_nonneg _) (mem_univ z)
  nlinarith [sq_abs (J e x z)]


private theorem left_right (v w : Site m → ℝ) (a : Site m → Bit) (b : Tape m)
    (x z : Site m) :
    left v a x * right w a b z =
      (v x * paritySign (a x)) * (w z * paritySign (a z) * paritySign (row (cube z) b)) /
        (Fintype.card (Site m) : ℝ) := by
  rw [left, right, div_mul_div_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]

theorem overlap_expand (v w : Site m → ℝ) (a : Site m → Bit) (X b e : Tape m) :
    c (step v a X) (step w a (X+b)) e =
      ∑ x, ∑ z, left v a x * right w a b z * J e x z *
        paritySign (row (cube x) X) * paritySign (row (cube z) X) := by
  simp only [c, step, sum_mul_sum]
  simp only [sum_mul, sum_div]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro z _
  rw [left_right, J, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro y _
  rw [map_add, sign_add]
  ring

theorem overlap_diag (v w : Site m → ℝ) (a : Site m → Bit) (X b e : Tape m) :
    (∑ x, left v a x * right w a b x * J e x x *
      paritySign (row (cube x) X) * paritySign (row (cube x) X)) =
      Fibers.singleBias e * c v w b := by
  rw [c, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [left_right, J_diag]
  calc
    _ = Fibers.singleBias e * (v x * w x * paritySign (row (cube x) b) /
        (Fintype.card (Site m) : ℝ)) * paritySign (a x) ^ 2 *
          paritySign (row (cube x) X) ^ 2 := by ring
    _ = _ := by rw [sign_sq, sign_sq, mul_one, mul_one]

/-- Pathwise recurrence. No averaging, independence or genericity of the
incoming vectors, phase pattern or three tapes is needed. -/
theorem overlap_step (v w : Site m → ℝ) (a : Site m → Bit) (X b e : Tape m) :
    c (step v a X) (step w a (X+b)) e - Fibers.singleBias e * c v w b =
      ∑ x, ∑ z, if x = z then 0 else
        left v a x * right w a b z * J e x z *
          paritySign (row (cube x) X) * paritySign (row (cube z) X) := by
  rw [overlap_expand, ← overlap_diag v w a X b e, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  let f (z : Site m) := left v a x * right w a b z * J e x z *
    paritySign (row (cube x) X) * paritySign (row (cube z) X)
  change (∑ z, f z) - f x = ∑ z, if x = z then 0 else f z
  have h (z : Site m) :
      (if x = z then 0 else f z) = f z - (if x = z then f z else 0) := by
    split <;> simp
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]

end
end GP.Overlap

