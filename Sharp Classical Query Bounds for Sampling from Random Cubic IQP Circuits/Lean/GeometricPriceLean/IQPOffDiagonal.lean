import GeometricPriceLean.IQPMoments
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.LinearCombination

/-!
# The conditional off-diagonal mean

The second moment of the off-diagonal sum is indexed by two ordered
pairs of sites. A surviving simple pairing can only repeat or reverse
the original ordered pair. All remaining survivors are controlled by
the four-slot counting theorem.
-/

noncomputable section
namespace GP.OffDiagonal
open GP.Cubic GP.Adaptive GP.Paths GP.Moments Finset
open scoped BigOperators Classical

variable {m : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def error (m : ℕ) := Real.sqrt (4 * ((Counting.overhead m 4 : ℝ) + 2) / (2:ℝ)^m)

def term (a a' : Site m → ℝ) (J : Site m → Site m → ℝ) (X : Tape m) :=
  ∑ x, ∑ z, if x = z then 0 else
    a x * a' z * J x z * paritySign (row (cube x) X) * paritySign (row (cube z) X)


/-- An ordered pair of sites. The same-site coefficient vanishes. -/
abbrev Edge (m : ℕ) := Site m × Site m

def entry (J : Site m → Site m → ℝ) (e : Edge m) :=
  if e.1 = e.2 then 0 else J e.1 e.2

def coeff (a a' : Site m → ℝ) (J : Site m → Site m → ℝ) (e : Edge m) :=
  a e.1 * a' e.2 * entry J e

def phase (X : Tape m) (e : Edge m) :=
  paritySign (row (cube e.1) X) * paritySign (row (cube e.2) X)

theorem term_sum (a a' : Site m → ℝ) (J : Site m → Site m → ℝ) (X : Tape m) :
    term a a' J X = ∑ e, coeff a a' J e * phase X e := by
  rw [term, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  by_cases h : x = z <;> simp [h, coeff, entry, phase, mul_assoc]

def slots (e f : Edge m) : GP.Moments.Array m 4 := ![e.1, e.2, f.1, f.2]

def reindex (m : ℕ) : (Edge m × Edge m) ≃ GP.Moments.Array m 4 where
  toFun p := slots p.1 p.2
  invFun p := ((p 0,p 1), (p 2,p 3))
  left_inv _ := rfl
  right_inv p := by ext i; fin_cases i <;> rfl

theorem term_sq (a a' : Site m → ℝ) (J : Site m → Site m → ℝ) (X : Tape m) :
    term a a' J X ^ 2 =
      ∑ e, ∑ f, coeff a a' J e * coeff a a' J f * paritySign (freq (slots e f) X) := by
  rw [term_sum, sq, sum_mul_sum]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  simp only [freq, Fin.sum_univ_four, LinearMap.add_apply, sign_add]
  change _ = coeff a a' J e * coeff a a' J f *
    (phase X e * paritySign (row (cube f.1) X) * paritySign (row (cube f.2) X))
  rw [mul_assoc (phase X e)]
  exact mul_mul_mul_comm _ _ _ _

theorem sign_mean (p : GP.Moments.Array m 4) :
    (𝔼 X, paritySign (freq p X)) = if Counting.Survives p then (1 : ℝ) else 0 := by
  by_cases h : Counting.Survives p
  · rw [if_pos h, (cubic_test p).mpr h]
    simp [paritySign]
  · rw [if_neg h, Fintype.expect_eq_sum_div_card, sign_sum _ (mt (cubic_test p).mp h), zero_div]

/-- Character orthogonality leaves precisely the surviving four-slot arrays. -/
theorem exact_square (a a' : Site m → ℝ) (J : Site m → Site m → ℝ) :
    (𝔼 X, term a a' J X ^ 2) = ∑ e, ∑ f, coeff a a' J e * coeff a a' J f *
      (if Counting.Survives (slots e f) then (1 : ℝ) else 0) := by
  simp_rw [term_sq, expect_sum_comm, ← mul_expect, sign_mean]

/-- With two distinct first sites, simple pairing forces the second
ordered pair to equal the first ordered pair or its reversal. -/
theorem repeat_or_reverse (e f : Edge m) (hne : e.1 ≠ e.2)
    (h : Counting.Paired (slots e f)) : f = e ∨ f = e.swap := by
  obtain ⟨u,⟨hu,ha⟩,_⟩ := h 0
  obtain ⟨v,⟨hv,hb⟩,_⟩ := h 1
  have distinct : u ≠ v := by
    rintro rfl
    exact hne (ha.symm.trans hb)
  fin_cases u <;> fin_cases v <;> simp [slots] at hu hv ha hb distinct
    <;> first
      | exact (hne ha.symm).elim
      | exact (hne hb).elim
      | exact Or.inl (Prod.ext ha hb)
      | exact Or.inr (Prod.ext hb ha)


theorem four_abs (a b c d : ℝ) :
    4 * (|a| * |b| * |c| * |d|) ≤ |a|^4 + |b|^4 + |c|^4 + |d|^4 := by
  linear_combination sq_nonneg (|a|^2 - |b|^2) +
    sq_nonneg (|c|^2 - |d|^2) + 2 * sq_nonneg (|a| * |b| - |c| * |d|)

omit [Nonempty Ω] in
/-- The four weights can be arbitrarily dependent. -/
theorem four_expect (a b c d : Ω → ℝ) {M : ℝ}
    (ha : (𝔼 i, |a i|^4) ≤ M) (hb : (𝔼 i, |b i|^4) ≤ M)
    (hc : (𝔼 i, |c i|^4) ≤ M) (hd : (𝔼 i, |d i|^4) ≤ M) :
    (𝔼 i, |a i| * |b i| * |c i| * |d i|) ≤ M := by
  have h := expect_le_expect (s := univ) (fun i _ => four_abs (a i) (b i) (c i) (d i))
  simp only [← mul_expect, expect_add_distrib] at h
  linarith only [ha,hb,hc,hd,h]

def kernel (J : Site m → Site m → ℝ) (e f : Edge m) : ℝ :=
  |entry J e| * |entry J f| * (if Counting.Survives (slots e f) then 1 else 0)

omit [Nonempty Ω] in
theorem coeff_bound (a a' : Ω → Site m → ℝ) (J : Site m → Site m → ℝ)
    {M : ℝ} (ha : ∀ x, (𝔼 i, |a i x|^4) ≤ M) (ha' : ∀ x, (𝔼 i, |a' i x|^4) ≤ M)
    (e f : Edge m) :
    (𝔼 i, coeff (a i) (a' i) J e * coeff (a i) (a' i) J f *
      (if Counting.Survives (slots e f) then (1 : ℝ) else 0)) ≤ M * kernel J e f := by
  have h := four_expect (fun i => a i e.1) (fun i => a' i e.2)
    (fun i => a i f.1) (fun i => a' i f.2) (ha _) (ha' _) (ha _) (ha' _)
  have hn : 0 ≤ kernel J e f := by
    unfold kernel
    split <;> positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hn)
  rw [expect_mul]
  apply expect_le_expect
  intro i _
  unfold kernel coeff
  split
  · apply (le_abs_self _).trans
    simp only [abs_mul, abs_one]
    exact le_of_eq (by ring)
  · simp

theorem entry_le (J : Site m → Site m → ℝ) (e : Edge m) :
    |entry J e| ≤ |J e.1 e.2| := by
  unfold entry
  split
  · rw [abs_zero]; exact abs_nonneg _
  · exact le_rfl

def costs (J : Site m → Site m → ℝ) (e f : Edge m) :=
  (if f = e then J e.1 e.2 ^ 2 else 0) +
  (if f = e.swap then (J e.1 e.2 ^ 2 + J e.2 e.1 ^ 2)/2 else 0) +
  (if slots e f ∈ bad m 4 then 1 else 0)

/-- A simple surviving term is charged to the two matrix entries.
An exceptional array is charged at most one. -/
theorem kernel_le (J : Site m → Site m → ℝ) (hJ : ∀ x z, |J x z| ≤ 1) (e f : Edge m) :
    kernel J e f ≤ costs J e f := by
  have hn : 0 ≤ costs J e f := by unfold costs; split_ifs <;> positivity
  by_cases hd : e.1 = e.2
  · simpa [kernel, entry, hd] using hn
  by_cases hs : Counting.Survives (slots e f)
  swap
  · simpa [kernel, hs] using hn
  rw [kernel, if_pos hs, mul_one]
  apply (mul_le_mul (entry_le J e) (entry_le J f) (abs_nonneg _) (abs_nonneg _)).trans
  by_cases hp : Counting.Paired (slots e f)
  · rcases repeat_or_reverse e f hd hp with rfl | rfl
    · rw [← sq, sq_abs, costs, if_pos rfl]
      exact (le_add_of_nonneg_right (by split <;> positivity)).trans
        (le_add_of_nonneg_right (by split <;> positivity))
    · rw [costs, if_pos rfl]
      change |J e.1 e.2| * |J e.2 e.1| ≤ _
      refine le_trans ?_ (le_add_of_nonneg_right (by split <;> positivity))
      refine le_trans ?_ (le_add_of_nonneg_left (by split <;> positivity))
      nlinarith only [sq_nonneg (|J e.1 e.2| - |J e.2 e.1|),
        sq_abs (J e.1 e.2), sq_abs (J e.2 e.1)]
  · have hbad : slots e f ∈ bad m 4 := mem_filter.mpr ⟨mem_univ _,hs,hp⟩
    rw [costs, if_pos hbad]
    exact (mul_le_one₀ (hJ _ _) (abs_nonneg _) (hJ _ _)).trans
      (le_add_of_nonneg_left (by split_ifs <;> positivity))


theorem bad_sum (m : ℕ) :
    (∑ e : Edge m, ∑ f : Edge m, if slots e f ∈ bad m 4 then (1 : ℝ) else 0) ≤
      (Counting.overhead m 4 : ℝ) * (Fintype.card (Site m) : ℝ) := by
  have h := (reindex m).sum_comp (fun p => if p ∈ bad m 4 then (1:ℝ) else 0)
  rw [Fintype.sum_prod_type] at h
  refine h.trans_le ?_
  rw [sum_boole, filter_univ_mem, site_card]
  have hc : (bad m 4).card ≤ Counting.overhead m 4 * 2^m := by
    simpa only [show 2*2 = 4 by decide, show 2-1 = 1 by decide, pow_one]
      using Counting.even_count m 2 (by decide)
  exact_mod_cast hc

theorem simple_sum (J : Site m → Site m → ℝ) :
    (∑ e : Edge m, ∑ f : Edge m,
      ((if f = e then J e.1 e.2 ^ 2 else 0) +
      (if f = e.swap then (J e.1 e.2 ^ 2 + J e.2 e.1 ^ 2)/2 else 0))) =
       2 * ∑ x, ∑ z, J x z ^ 2 := by
  have h : (∑ e : Edge m, J e.2 e.1 ^ 2) = ∑ e : Edge m, J e.1 e.2 ^ 2 :=
    (Equiv.prodComm (Site m) (Site m)).sum_comp (fun e => J e.1 e.2 ^ 2)
  simp only [sum_add_distrib, Fintype.sum_ite_eq']
  rw [← sum_div, sum_add_distrib, h, Fintype.sum_prod_type]
  ring

theorem kernel_sum (J : Site m → Site m → ℝ)
    (hJ : (∑ x, ∑ z, J x z ^ 2) ≤ (Fintype.card (Site m):ℝ))
    (hJ' : ∀ x z, |J x z| ≤ 1) :
    ∑ e, ∑ f, kernel J e f ≤
      ((Counting.overhead m 4:ℝ) + 2) * Fintype.card (Site m) := by
  refine (sum_le_sum fun e _ => sum_le_sum fun f _ => kernel_le J hJ' e f).trans ?_
  have h := simple_sum J
  unfold costs
  simp only [sum_add_distrib] at h ⊢
  linarith only [h,hJ,bad_sum m]


omit [Nonempty Ω] in
/-- Conditional second moment after averaging the current tape and
the randomness generating the previous amplitudes. -/
theorem square_bound (a a' : Ω → Site m → ℝ) (J : Site m → Site m → ℝ)
    (ha : ∀ x, (𝔼 i, |a i x|^4) ≤ 4 / (Fintype.card (Site m):ℝ)^2)
    (ha' : ∀ x, (𝔼 i, |a' i x|^4) ≤ 4 / (Fintype.card (Site m):ℝ)^2)
    (hJ : (∑ x, ∑ z, J x z ^ 2) ≤ (Fintype.card (Site m):ℝ))
    (hJ' : ∀ x z, |J x z| ≤ 1) :
    (𝔼 i, 𝔼 X, term (a i) (a' i) J X ^ 2) ≤
      4 * ((Counting.overhead m 4 : ℝ) + 2) / (2:ℝ)^m := by
  simp_rw [exact_square, expect_sum_comm]
  refine (sum_le_sum fun e _ => sum_le_sum fun f _ => coeff_bound a a' J ha ha' e f).trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (kernel_sum J hJ hJ') (by positivity :
    (0:ℝ) ≤ 4 / (Fintype.card (Site m):ℝ)^2)).trans_eq ?_
  rw [site_card, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

/-- Jensen's inequality for two successive finite expectations. -/
theorem mean_square (g : Ω → ℝ) : (𝔼 i, g i)^2 ≤ 𝔼 i, (g i)^2 := by
  have h := expect_nonneg (s := univ)
    (fun i _ => sq_nonneg (g i - (𝔼 j, g j)))
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    ← expect_mul, ← mul_expect] at h
  linarith only [h]

/-- No independence is required between the two incoming random
vectors. The fresh tape is uniform at each fixed previous input. -/
theorem bound (a a' : Ω → Site m → ℝ) (J : Site m → Site m → ℝ)
    (ha : ∀ x, (𝔼 i, |a i x|^4) ≤ 4 / (Fintype.card (Site m):ℝ)^2)
    (ha' : ∀ x, (𝔼 i, |a' i x|^4) ≤ 4 / (Fintype.card (Site m):ℝ)^2)
    (hJ : (∑ x, ∑ z, J x z ^ 2) ≤ (Fintype.card (Site m):ℝ))
    (hJ' : ∀ x z, |J x z| ≤ 1) :
    (𝔼 i, 𝔼 X, |term (a i) (a' i) J X|) ≤ error m := by
  apply Real.le_sqrt_of_sq_le
  refine (mean_square _).trans (le_trans ?_ (square_bound a a' J ha ha' hJ hJ'))
  apply expect_le_expect
  intro i _
  simpa only [sq_abs] using mean_square (fun X => |term (a i) (a' i) J X|)

end GP.OffDiagonal
