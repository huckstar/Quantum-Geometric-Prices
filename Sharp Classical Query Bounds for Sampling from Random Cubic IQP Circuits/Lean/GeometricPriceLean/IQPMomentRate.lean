import GeometricPriceLean.IQPMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform exponential error for the moments in Appendix C.
The order and the allowed logarithmic excess over a flat vector can
both grow up to the fourth root of the number of qubits. -/
namespace GP.Moments
open GP.Wick GP.Cubic Real Filter Asymptotics
noncomputable section

theorem match_size : ∀ n : ℕ, matchCount n ≤ 2^(n*n)
  | 0 => le_rfl
  | 1 => by decide
  | n+2 => by
    rw [matchCount]
    refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := n+1)).le (match_size n)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem log_two_range : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem overhead_log {m t : ℕ} {s : ℝ} (hs : 16 ≤ s) (hm : s^4 = m)
    (ht : (t:ℝ) ≤ s) :
    log (Counting.overhead m t) ≤ 11*s^2 := by
  have hl : log ((m:ℝ)+1) ≤ 4*s := by
    have ha : (m:ℝ)+1 ≤ (s+1)^4 := by
      rw [← hm]
      have hs₀ : 0 ≤ s := by linarith
      nlinarith [sq_nonneg s, pow_nonneg hs₀ 3]
    have h := log_le_log (by positivity) ha
    rw [log_pow] at h
    push_cast at h
    linarith [log_le_sub_one_of_pos (show 0 < s+1 by linarith)]
  unfold Counting.overhead
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  simp only [log_pow]
  push_cast
  have h1 : t*log ((m:ℝ)+1) ≤ t*(4*s) := mul_le_mul_of_nonneg_left hl (by positivity)
  have h2 : (t:ℝ)^2*log 2 ≤ t^2 := mul_le_of_le_one_right (sq_nonneg _) log_two_range.2
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ s by linarith),
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t) ht 2]

theorem multiplicity_log {t : ℕ} {s : ℝ} (hs : 16 ≤ s) (ht : (t:ℝ) ≤ s) :
    log (1 + (matchCount t : ℝ)) ≤ 2*s^2 := by
  have hx : 1 + (matchCount t:ℝ) ≤ 2^(t*t+1) := by
    have h1 : (1:ℝ) ≤ 2^(t*t) := one_le_pow₀ (by norm_num)
    have h2 : (matchCount t:ℝ) ≤ 2^(t*t) := by exact_mod_cast match_size t
    rw [pow_succ]
    linarith
  have h := log_le_log (by positivity) hx
  rw [log_pow] at h
  push_cast at h
  have hl := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ t*t+1) log_two_range.2
  nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ t) ht 2]

def flatBound (m : ℕ) (s : ℝ) := (2:ℝ)^s / √((2:ℝ)^m)

theorem rate_arithmetic {m t j : ℕ} {s : ℝ}
    (hs : 16 ≤ s) (hm : s^4 = m) (ht : (t:ℝ) ≤ s) (hj : 2*j+1 ≤ t) :
    (Counting.overhead m t : ℝ) * ((2:ℝ)^m)^j *
      (flatBound m s ^ t * (1 + (matchCount t:ℝ))) ≤ exp (-(m:ℝ)/8) := by
  have ho : (0:ℝ) < Counting.overhead m t := by unfold Counting.overhead; positivity
  have hb : 0 < flatBound m s := by unfold flatBound; positivity
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_exp, log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, flatBound, log_div (by positivity) (by positivity),
      log_rpow (by norm_num), log_sqrt (by positivity), log_pow]
  have h1 : (t:ℝ)*(s*log 2) ≤ s^2 := by
    have ha := mul_le_of_le_one_right (show 0 ≤ s by linarith) log_two_range.2
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (t:ℝ) by positivity),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ s by linarith)]
  have h2 : (2:ℝ)*j+1 ≤ t := by exact_mod_cast hj
  have h3 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (m:ℝ) * log 2 from mul_nonneg (by positivity) (by linarith [log_two_range.1]))
  have h4 := mul_le_mul_of_nonneg_left log_two_range.1 (show 0 ≤ (m:ℝ) by positivity)
  have h5 : 112 * s^2 ≤ m := by
    rw [← hm]
    have hss : 112 ≤ s^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hss (sq_nonneg s)]
  nlinarith only [h1,h3,h4,h5,overhead_log hs hm ht,multiplicity_log hs ht]

theorem uniform_moment_error {m : ℕ} (b : Site m → ℝ) {s : ℝ}
    (hs : 16 ≤ s) (hm : s^4 = m)
    (hb : ∀ x, |b x| ≤ flatBound m s) (t : ℕ) (ht : (t:ℝ) ≤ s) :
    |moment b t - gaussian (∑ x, b x^2) t| ≤ exp (-(m:ℝ)/8) := by
  rcases Nat.even_or_odd t with ⟨q,hq⟩ | ⟨q,hq⟩
  · rw [hq, ← two_mul] at ht ⊢
    by_cases h : 0 < q
    · exact (even_bound b hb q h).trans (rate_arithmetic hs hm ht (by omega))
    · have hz : q = 0 := by omega
      rw [hz]
      have hc : (0:ℝ) < Fintype.card (Tape m) := by positivity
      simpa [moment, gaussian, hc.ne'] using (exp_pos (-(m:ℝ)/8)).le
  · rw [hq] at ht ⊢
    rw [gaussian_odd, sub_zero]
    refine (odd_bound b hb q).trans (le_trans ?_ (rate_arithmetic hs hm ht
      (show 2*q+1 ≤ 2*q+1 by omega)))
    have hn : 0 ≤ flatBound m s := (abs_nonneg _).trans (hb 0)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_mul_of_one_le_right (by positivity) (by simp)

end
end GP.Moments
