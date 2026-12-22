import Mathlib.Tactic.LinearCombination
import GeometricPriceLean.IQPSingle

/-! Quantitative Fourier-box arithmetic for Lemma 7.
Put u = m^(1/100). On the frequency box the projection variance is
at most u^12, compared with Taylor order 2 ceil(u^20). -/
namespace GP.Box
open Real GP.Wick GP.Cubic GP.Moments Finset
noncomputable section

theorem wick_factorial (v : ℝ) (q : ℕ) :
    gaussian v (2*q) * q.factorial = ((2*q).factorial : ℝ) * (v/2)^q := by
  induction q with
  | zero => simp [gaussian]
  | succ q ih =>
    rw [show 2*(q+1) = 2*q+2 by omega, gaussian, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]
    push_cast
    linear_combination (2*(q:ℝ)+1)*v*(q+1)*ih

theorem remainder {v : ℝ} {q : ℕ} (hv : 0 ≤ v)
    (hvq : v/2 ≤ q * exp (-7)) :
    gaussian v (2*q) / (↑((2*q).factorial) : ℝ) ≤ exp (-6*q) := by
  have h₀ : (0:ℝ) < q.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h₁ : (0:ℝ) < (2*q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc
    _ = (v/2)^q / (q.factorial:ℝ) := by
      rw [div_eq_div_iff h₁.ne' h₀.ne', wick_factorial, mul_comm]
    _ ≤ ((q:ℝ)*exp (-7))^q / q.factorial := by gcongr
    _ = ((q:ℝ)^q / q.factorial) * exp (q*(-7:ℝ)) := by rw [exp_nat_mul, mul_pow]; ring
    _ ≤ exp q * exp (q*(-7:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp _ (by positivity) q) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem cf_arithmetic {v : ℝ} {m q : ℕ} (hq : 1 ≤ (q:ℝ)) (hv : 0 ≤ v)
    (hvq : v/2 ≤ q * exp (-7)) (hm : 48*(q:ℝ) ≤ m) :
    (↑(2*q):ℝ) * exp (-(m:ℝ)/8) +
        (2 * gaussian v (2*q) + exp (-(m:ℝ)/8)) / ((2*q-1).factorial:ℝ) ≤
      exp (-(q:ℝ)) := by
  have hq0 : 0 < q := by exact_mod_cast (show (0:ℝ) < q by linarith)
  have hf : (1:ℝ) ≤ (2*q-1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hf' : (0:ℝ) < (2*q-1).factorial := by linarith
  have hfact : (↑((2*q).factorial) : ℝ) = 2*q * ((2*q-1).factorial : ℝ) := by
    have h := Nat.factorial_succ (2*q-1)
    rw [Nat.sub_add_cancel (show 1 ≤ 2*q by omega)] at h
    exact_mod_cast h
  have hq' : (0:ℝ) < q := by positivity
  have h1 := remainder hv hvq
  rw [hfact, div_le_iff₀ (by positivity)] at h1
  have h2 : exp (-(m:ℝ)/8) ≤ exp (-6*q) := exp_le_exp.mpr (by linarith)
  have h3 : (2 * gaussian v (2*q) + exp (-(m:ℝ)/8)) / ((2*q-1).factorial:ℝ) ≤
      (4*q+1)*exp (-6*q) := by
    rw [div_le_iff₀ hf']
    nlinarith only [h1,h2,le_mul_of_one_le_right (exp_pos (-6*(q:ℝ))).le hf]
  push_cast
  calc
    _ ≤ (6*(q:ℝ)+1)*exp (-6*q) := by
      nlinarith only [h3, mul_le_mul_of_nonneg_left h2 hq'.le]
    _ ≤ exp (5*q) * exp (-6*q) := by
      have ha := Real.add_one_le_exp (2*(q:ℝ))
      have hb := Real.add_one_le_exp (3*(q:ℝ))
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [show (5:ℝ)*q=2*q+3*q by ring,exp_add]
      nlinarith [mul_le_mul ha hb (by positivity) (exp_pos _).le]
    _ = _ := by rw [← exp_add]; congr 1; ring

variable {m : ℕ} {ι : Type} [Fintype ι]

def combine (b : ι → Site m → ℝ) (ω : ι → ℝ) (x : Site m) := ∑ i, ω i * b i x

theorem variance_bound {b : ι → Site m → ℝ} (h : ∀ i, ∑ x, b i x ^ 2 = 1)
    {u : ℝ} (hu : 1 ≤ u) (hd : Fintype.card ι ≤ u) {ω : ι → ℝ}
    (hw : ∀ i, |ω i| ≤ u^5) : ∑ x, combine b ω x ^ 2 ≤ u^12 := by
  have hp : 0 ≤ u := by linarith
  have h1 : ∑ i, ω i ^ 2 ≤ u^11 := by
    refine (sum_le_sum (g := fun _ => (u^5)^2) ?_).trans ?_
    · intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _
    · rw [sum_const,card_univ,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by ring)
  refine (sum_le_sum (fun x _ => sum_mul_sq_le_sq_mul_sq univ ω (fun i => b i x))).trans ?_
  rw [← mul_sum,sum_comm (s := (univ : Finset (Site m)))]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact (mul_le_mul h1 hd (by positivity) (by positivity)).trans_eq (by ring)

theorem combine_bound {b : ι → Site m → ℝ} {u : ℝ} (hu : 16 ≤ u)
    (hd : Fintype.card ι ≤ u) {ω : ι → ℝ} (hw : ∀ i, |ω i| ≤ u^5)
    (hb : ∀ i x, |b i x| ≤ flatBound m (u^10)) (x : Site m) :
    |combine b ω x| ≤ flatBound m (u^25) := by
  have hp : 0 < u := by linarith
  have hl : u^6 * (2:ℝ)^(u^10) ≤ (2:ℝ)^(u^25) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by norm_num),
      log_rpow (by norm_num)]
    push_cast
    have h1 := pow_le_pow_right₀ (show 1 ≤ u by linarith) (show 11 ≤ (25:ℕ) by decide)
    have h2 := pow_le_pow_right₀ (show 1 ≤ u by linarith) (show 1 ≤ (10:ℕ) by decide)
    have h3 : 16 * u^10 ≤ u^11 := by rw [show u^11 = u*u^10 by ring]; gcongr
    nlinarith only [h1,h2,h3,hp,log_le_sub_one_of_pos hp,
      mul_le_mul_of_nonneg_left log_two_range.1 (show 0 ≤ u^25 by positivity),
      mul_le_mul_of_nonneg_left log_two_range.2 (show 0 ≤ u^10 by positivity)]
  unfold combine
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => u^5 * flatBound m (u^10)) ?_).trans ?_
  · intro i _
    rw [abs_mul]
    exact mul_le_mul (hw i) (hb i x) (abs_nonneg _) (by positivity)
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold flatBound
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, show u*u^5=u^6 by ring]
  exact div_le_div_of_nonneg_right hl (by positivity)

end
end GP.Box
