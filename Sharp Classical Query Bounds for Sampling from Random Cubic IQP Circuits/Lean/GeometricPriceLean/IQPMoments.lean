import GeometricPriceLean.IQPWick
import GeometricPriceLean.IQPCounting

/-! Moment comparison from a uniform tape of coefficients.
A deterministic real weight can absorb both Walsh and public phase signs.
The estimates hold in finite dimension, including for weights obtained
by combining repeated vectors in a multivariate characteristic function. -/
namespace GP.Moments
open Finset Module GP.Adaptive GP.Paths GP.Cubic GP.Wick
open scoped Classical
noncomputable section

variable {m t : ℕ}
abbrev Array (m t : ℕ) := Fin t → Site m
def freq (p : Array m t) : Dual Bit (Tape m) := ∑ s, row (cube (p s))

theorem cubic_test (p : Array m t) :
    freq p = 0 ↔ Counting.Survives p := by
  have aux (a : Triple m) : freq p (Pi.single a 1) = ∑ s, ∏ i ∈ a.val, p s i := by
    simp only [freq, LinearMap.sum_apply, row_single, cube]
  constructor
  · intro h i j k hij hik hjk
    let a : Triple m := ⟨{i,j,k},card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩⟩
    have he := aux a
    rw [h, LinearMap.zero_apply] at he
    simpa [a,hij,hik,hjk,mul_assoc] using he.symm
  · intro h
    apply LinearMap.ext
    intro X
    simp only [freq, LinearMap.sum_apply, row_eval, LinearMap.zero_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    rw [← Finset.sum_mul]
    obtain ⟨i,j,k,hij,hik,hjk,e⟩ := card_eq_three.mp a.property
    have ha : ∑ s, cube (p s) a = 0 := by
      simpa [cube,e,hij,hik,hjk,mul_assoc] using h i j k hij hik hjk
    rw [ha,zero_mul]

def sumPhase (b : Site m → ℝ) (X : Tape m) : ℝ :=
  ∑ x, b x * paritySign (row (cube x) X)

def moment (b : Site m → ℝ) (t : ℕ) :=
  (∑ X, (sumPhase b X)^t) / Fintype.card (Tape m)

theorem expand (b : Site m → ℝ) (X : Tape m) (t : ℕ) :
    (sumPhase b X)^t =
      ∑ p : Array m t, term b p * paritySign (freq p X) := by
  rw [sumPhase, Fintype.sum_pow]
  apply Fintype.sum_congr
  intro p
  simp only [prod_mul_distrib, sign_prod, term, freq, LinearMap.sum_apply]

theorem exact_moment (b : Site m → ℝ) (t : ℕ) :
    moment b t = ∑ p : Array m t, term b p * (if Counting.Survives p then 1 else 0) := by
  unfold moment
  simp_rw [expand]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro p _
  rw [← Finset.mul_sum]
  by_cases h : Counting.Survives p
  · rw [if_pos h, (cubic_test p).mpr h]
    have hc : (0:ℝ) < Fintype.card (Tape m) := by positivity
    simp [paritySign, hc.ne']
  · rw [if_neg h, sign_sum _ (mt (cubic_test p).mp h)]
    simp

theorem wick_survives (p : Array m t) (h : mult t p ≠ 0) : Counting.Survives p := by
  intro i j k _ _ _
  exact Wick.cancel (fun x : Site m => x i*x j*x k) t p h

def bad (m t : ℕ) := (univ : Finset (Array m t)).filter
  (fun p => Counting.Survives p ∧ ¬ Counting.Paired p)

theorem discrepancy (b : Site m → ℝ) (t : ℕ) :
    moment b t - gaussian (∑ x, b x^2) t =
      ∑ p ∈ bad m t, term b p * (1 - mult t p) := by
  rw [exact_moment, ← sum_wick, ← sum_sub_distrib, bad, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : Counting.Survives p
  · by_cases h' : Counting.Paired p
    · have he : mult t p = 1 := simple_mult t p h'
      simp [h,h',he]
    · simp [h,h',mul_sub]
  · have he : mult t p = 0 := by_contra fun hn => h (wick_survives p hn)
    simp [h,he]

theorem finite_bound (b : Site m → ℝ) {B : ℝ} (hb : ∀ x, |b x| ≤ B) (t : ℕ) :
    |moment b t - gaussian (∑ x, b x^2) t| ≤
      (bad m t).card * (B^t * (1 + (matchCount t : ℝ))) := by
  rw [discrepancy]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p _
  rw [abs_mul]
  apply mul_le_mul _ _ (abs_nonneg _) (pow_nonneg ((abs_nonneg _).trans (hb 0)) _)
  · rw [term, abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hb (p i))).trans_eq
      (by rw [prod_const,card_univ,Fintype.card_fin])
  · have h : (mult t p : ℝ) ≤ matchCount t := by exact_mod_cast mult_le t p
    exact (abs_sub _ _).trans (by rw [abs_one, Nat.abs_cast]; gcongr)

theorem even_bound (b : Site m → ℝ) {B : ℝ} (hb : ∀ x, |b x| ≤ B) (q : ℕ) (hq : 0 < q) :
    |moment b (2*q) - gaussian (∑ x, b x^2) (2*q)| ≤
      (Counting.overhead m (2*q) : ℝ) * ((2:ℝ)^m)^(q-1) *
        (B^(2*q) * (1 + (matchCount (2*q) : ℝ))) := by
  have hB := (abs_nonneg _).trans (hb 0)
  refine (finite_bound b hb _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Counting.even_count m q hq

theorem gaussian_odd (v : ℝ) (q : ℕ) : gaussian v (2*q+1) = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [show 2*(q+1)+1 = (2*q+1)+2 by omega, gaussian, ih, mul_zero]

theorem odd_bound (b : Site m → ℝ) {B : ℝ} (hb : ∀ x, |b x| ≤ B) (q : ℕ) :
    |moment b (2*q+1)| ≤
      (Counting.overhead m (2*q+1) : ℝ) * ((2:ℝ)^m)^q * B^(2*q+1) := by
  have hB := (abs_nonneg _).trans (hb 0)
  let A := (univ : Finset (Array m (2*q+1))).filter Counting.Survives
  have h : moment b (2*q+1) = ∑ p ∈ A, term b p := by
    rw [exact_moment]
    simp [A, sum_filter]
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ A, B^(2*q+1) := by
      apply sum_le_sum
      intro p _
      rw [term, abs_prod]
      exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hb (p i))).trans_eq
        (by rw [prod_const,card_univ,Fintype.card_fin])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Counting.odd_count m q) (by positivity)

end
end GP.Moments
