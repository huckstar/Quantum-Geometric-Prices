import NL.CubicExpansion

/-! # Non-asymptotic second and third density moments for random cubic IQP -/
namespace GP.Nonlinear
noncomputable section

namespace Rows
open Finset
variable {n p k : ℕ}

lemma paired_sum_eq (b : CPoint n p → ZMod 2) :
    (∑ x ∈ pairedFour n p, weight b x) = (pairedFour n p).card := by
  have he : ∀ x ∈ pairedFour n p, weight b x = 1 := by
    intro x hx
    unfold weight
    rw [pairedFour_sum hx b, walSign_zero]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one]

lemma unpaired_sum_ge (b : CPoint n p → ZMod 2) :
    -(↑(sparse n p 4).card : ℝ) ≤ ∑ x ∈ sparse n p 4, weight b x := by
  calc
    _ = ∑ _x ∈ sparse n p 4, (-1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      unfold weight walSign
      split <;> norm_num

lemma survivors_sum_le (b : CPoint n p → ZMod 2) (k : ℕ) :
    (∑ x ∈ survivors n p k, weight b x) ≤ (survivors n p k).card := by
  calc
    _ ≤ ∑ _x ∈ survivors n p k, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      unfold weight walSign
      split <;> norm_num
    _ = _ := by simp

lemma sum_four (b : CPoint n p → ZMod 2) :
    (∑ x ∈ survivors n p 4, weight b x) =
      (pairedFour n p).card + (∑ x ∈ sparse n p 4, weight b x) := by
  have hsub : sparse n p 4 ⊆ survivors n p 4 := by
    intro x hx
    exact (mem_survivors _).mpr ((mem_sparse _).mp hx).1
  rw [← paired_sum_eq b]
  exact (Finset.sum_sdiff hsub).symm

lemma lower_real (m e a d y : ℝ) (hm : 1 ≤ m) (he : 1 ≤ e) (hs : 10000 * e ≤ m)
    (ha : 3*m^2 ≤ a + 3*m) (hd : d ≤ m * e) (hy : -d ≤ y) :
    2999/1000 ≤ (a+y)/m^2 := by
  have hpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  rw [le_div_iff₀ (pow_pos hpos _)]
  linarith only [ha,hd,hy,mul_le_mul_of_nonneg_left hs hpos.le,
    mul_le_mul_of_nonneg_left he hpos.le,sq_nonneg m]

lemma upper_real (m e y : ℝ) (hm : 1 ≤ m) (he : 1 ≤ e) (hs : 10000 * e ≤ m)
    (hy : y ≤ 15*m^3 + 35*m^2*e + m*e) :
    y/m^3 ≤ 1501/100 := by
  have hpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have he' : 0 ≤ e := by linarith
  have hme : m*e ≤ m^2*e := by
    have hm' : m ≤ m^2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hm' he'
  rw [div_le_iff₀ (pow_pos hpos _)]
  linarith only [hy,hme,mul_le_mul_of_nonneg_left hs (sq_nonneg m),pow_pos hpos 3]

end Rows

open Rows in
/-- Concrete, unconditioned fourth and sixth amplitude moments. The public phase
is completely arbitrary and fixed independently of the random cubic input. -/
theorem cubic_moments {n p : ℕ} (b : CPoint n p → ZMod 2)
    (hsize : 10000 * (n+2*p+1)^64 ≤ 2^(n+2*p)) :
    (2999/1000 : ℝ) ≤ uavg (fun X : CInput n p =>
      uavg (fun y => (cubicWalsh (cubicPhase b X) y)^2)) ∧
    uavg (fun X : CInput n p =>
      uavg (fun y => (cubicWalsh (cubicPhase b X) y)^3)) ≤ 1501/100 := by
  have hm : (1:ℝ) ≤ (Fintype.card (CPoint n p) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (CPoint n p) from Fintype.card_pos)
  have he : (1:ℝ) ≤ ((n+2*p+1 : ℕ) : ℝ)^64 := by
    exact_mod_cast (show 1 ≤ (n+2*p+1)^64 from Nat.one_le_pow _ _ (by omega))
  have hs : (10000:ℝ)*((n+2*p+1 : ℕ) : ℝ)^64 ≤ (Fintype.card (CPoint n p) : ℝ) := by
    rw [card_points]
    exact_mod_cast hsize
  constructor
  · rw [moment_expansion, show 2*2=4 by rfl, sum_four]
    refine lower_real _ _ _ (↑(sparse n p 4).card : ℝ) _ hm he hs ?_ ?_ (unpaired_sum_ge b)
    · exact_mod_cast paired_lower n p
    · exact_mod_cast sparse_bound (k:=4) n p (Or.inl rfl)
  · rw [moment_expansion, show 2*3=6 by rfl]
    refine upper_real _ _ _ hm he hs ((survivors_sum_le b 6).trans ?_)
    exact_mod_cast survivors_six n p
end
end GP.Nonlinear
