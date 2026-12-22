import GeometricPriceLean.IQPMultiLaw
import GeometricPriceLean.IQPOverlap
import GeometricPriceLean.IQPOffDiagonal

/-! Propagate the overlap up to the final layer. At each step exactly one
fresh random coefficient tape is shared by the circuit and its translate. -/
namespace GP.Multi
open GP.Cubic GP.Adaptive GP.Paths GP.Overlap GP.Fibers Finset
open scoped BigOperators
noncomputable section

variable {m n : ℕ} (a : Public m n) (b : Input m n)

def corr (is : List (Fin n)) (e : Tape m) (X : Input m n) :=
  c (pref a is X) (pref a is (X+b)) e

def rho (b : Input m n) := ∏ i, singleBias (b i)

theorem rho_abs : |rho b| ≤ 1 := by
  rw [rho, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Pair.bias_abs _)

theorem corr_abs (is : List (Fin n)) (e : Tape m) (X : Input m n) :
    |corr a b is e X| ≤ 1 := c_abs _ _ e (pref_norm _ _ _) (pref_norm _ _ _)

theorem pref_step (is : List (Fin n)) (j : Fin n) (X : Input m n) :
    pref a (j::is) X = step (pref a is X) (a j) (X j) := by
  funext y
  simp only [pref, layers, List.map_cons, run, layer,
    LinearMap.comp_apply, LinearMap.proj_apply, step]

theorem drift (is : List (Fin n)) (j : Fin n) (hj : j ∉ is) (e : Tape m)
    (h4 : ∀ x, (𝔼 X, |pref a is X x|^4) ≤ 4) :
    (𝔼 X, |corr a b (j::is) e X - singleBias e * corr a b is (b j) X|) ≤
    OffDiagonal.error m := by
  let v (X : Input m n) := left (pref a is X) (a j)
  let w (X : Input m n) := right (pref a is (X+b)) (a j) (b j)
  let f (X : Input m n) (Y : Tape m) := |OffDiagonal.term (v X) (w X) (J e) Y|
  have hf (X Z : Input m n) (hz : ∀ i ∈ is, X i = Z i) : f X = f Z := by
    have he : ∀ i ∈ is, (X+b) i = (Z+b) i := by
      intro i hi
      simp [hz i hi]
    unfold f v w
    rw [pref_congr a is hz,pref_congr a is he]
  have heq (X : Input m n) :
      |corr a b (j::is) e X - singleBias e * corr a b is (b j) X| = f X (X j) := by
    simp only [corr, pref_step, Pi.add_apply, overlap_step]
    rfl
  simp_rw [heq]
  rw [fresh_avg is j hj f hf]
  refine OffDiagonal.bound v w (J e) ?_ ?_ (J_sq e).le (J_abs e)
  · intro x
    simp only [v, left_four, ← expect_div]
    exact div_le_div_of_nonneg_right (h4 x) (by positivity)
  · intro x
    have h : (𝔼 X, |pref a is (X+b) x|^4) = 𝔼 X, |pref a is X x|^4 :=
      Fintype.expect_equiv (Equiv.addRight b) _ _ (fun _ => rfl)
    simp only [w, right_four, ← expect_div, h]
    exact div_le_div_of_nonneg_right (h4 x) (by positivity)

theorem propagate (h4 : ∀ is : List (Fin n), is.Nodup → ∀ x,
    (𝔼 X, |pref a is X x|^4) ≤ 4) (is : List (Fin n)) (h : is.Nodup) (e : Tape m) :
    (𝔼 X, |corr a b is e X - singleBias e * ∏ i ∈ is.toFinset, singleBias (b i)|) ≤
      (is.length : ℝ) * OffDiagonal.error m := by
  induction is generalizing e with
  | nil =>
    have h (X : Input m n) : corr a b [] e X = singleBias e := c_one e
    simp [h]
  | cons j is ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp h
    simp only [List.toFinset_cons, prod_insert (show j ∉ is.toFinset by simpa),
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm (_ * OffDiagonal.error m)]
    refine le_trans ?_ (add_le_add (drift a b is j hj e (h4 is hn)) (ih hn (b j)))
    rw [← expect_add_distrib]
    apply expect_le_expect
    intro X _
    refine (abs_sub_le _ (singleBias e * corr a b is (b j) X) _).trans ?_
    rw [← mul_sub, abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (Pair.bias_abs _))

theorem full_corr (h4 : ∀ is : List (Fin n), is.Nodup → ∀ x,
    (𝔼 X, |pref a is X x|^4) ≤ 4) (is : List (Fin n)) (j : Fin n)
    (hf : (List.finRange n).reverse = j::is) :
    (𝔼 X, |corr a b is (b j) X - rho b|) ≤ (n:ℝ) * OffDiagonal.error m := by
  have hn : (j::is).Nodup := by rw [← hf]; simp; exact List.nodup_finRange n
  obtain ⟨hj, hi⟩ := List.nodup_cons.mp hn
  have hall : (j::is).toFinset = univ := by rw [← hf]; ext i; simp
  have hs : rho b = singleBias (b j) * ∏ i ∈ is.toFinset, singleBias (b i) := by
    rw [rho, ← hall, List.toFinset_cons, prod_insert (by simpa)]
  have hlen : is.length ≤ n := by
    have e := congrArg List.length hf
    simp at e
    omega
  rw [hs]
  exact (propagate a b h4 is hi (b j)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) (Real.sqrt_nonneg _))

theorem rows_cross (y : Site m) (is : List (Fin n)) (j : Fin n) (X : Input m n) :
    ∑ x, rows a b y is j X 0 x * rows a b y is j X 1 x = corr a b is (b j) X := by
  unfold corr c
  refine sum_congr rfl fun x _ => ?_
  simp only [rows, Matrix.cons_val_zero, Matrix.cons_val_one, Pair.shift_vec]
  linear_combination (pref a is X x * pref a is (X+b) x * paritySign (row (cube x) (b j))) *
    Single.vec_sq (a j) y x

def variance (ω : Fin 2 → ℝ) (r : ℝ) := ω 0 ^ 2 + ω 1 ^ 2 + 2 * ω 0 * ω 1 * r

theorem variance_eq (y : Site m) (is : List (Fin n)) (j : Fin n) (X : Input m n)
    (ω : Fin 2 → ℝ) :
    ∑ x, GP.Box.combine (rows a b y is j X) ω x ^ 2 = variance ω (corr a b is (b j) X) := by
  let v := rows a b y is j X
  have h (x : Site m) : GP.Box.combine v ω x ^ 2 =
      ω 0 ^ 2 * v 0 x ^ 2 + ω 1 ^ 2 * v 1 x ^ 2 +
        (2 * ω 0 * ω 1) * (v 0 x * v 1 x) := by
    rw [GP.Box.combine, Fin.sum_univ_two]
    ring
  change ∑ x, GP.Box.combine v ω x ^ 2 = _
  simp_rw [h, sum_add_distrib, ← Finset.mul_sum]
  simp only [v, rows_norm, rows_cross, mul_one, variance]

end
end GP.Multi
