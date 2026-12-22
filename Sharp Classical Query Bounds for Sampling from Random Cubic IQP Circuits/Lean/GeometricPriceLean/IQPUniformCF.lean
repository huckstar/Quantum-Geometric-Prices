import GeometricPriceLean.IQPBox
import GeometricPriceLean.IQPCharacteristic

/-! A common characteristic function estimate holding for every direction
inside the frequency box in Appendix C. No rank condition is imposed. -/
namespace GP.Box
open Real GP.Cubic GP.Characteristic GP.Moments Finset
noncomputable section
variable {m : ℕ} {ι : Type} [Fintype ι]

theorem small_ratio {u v : ℝ} (hu : 64 ≤ u) (hv : v ≤ u^12) :
    v/2 ≤ (⌈u^20⌉₊:ℝ) * exp (-7) := by
  have hp : 0 < u := by linarith
  have h₁ : exp 7 ≤ u^8 := by
    have h : (2:ℝ)^6 ≤ u := by norm_num; exact hu
    have hh := log_le_log (by positivity) h
    rw [log_pow] at hh
    apply (log_le_log_iff (exp_pos _) (by positivity)).mp
    rw [log_exp, log_pow]
    push_cast at *
    linarith [log_two_range.1]
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ u^12 * u^8 := mul_le_mul (by linarith [show 0 ≤ u^12 by positivity]) h₁
      (exp_pos _).le (by positivity)
    _ = u^20 := by ring
    _ ≤ _ := Nat.le_ceil _

theorem cutoff {u : ℝ} (hu : 64 ≤ u) (hm : u^100 = m) :
    1 ≤ (⌈u^20⌉₊:ℝ) ∧ (↑(2*⌈u^20⌉₊):ℝ) ≤ u^25 ∧ 48*(⌈u^20⌉₊:ℝ) ≤ m := by
  have hu1 : 1 ≤ u := by linarith
  have hi := one_le_pow₀ hu1 (n := 20)
  have hl := Nat.ceil_lt_add_one (show 0 ≤ u^20 by positivity)
  have hf : 64*u^20 ≤ u^21 := by
    rw [pow_succ, mul_comm (64:ℝ)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hh : 2*u^21 ≤ u^22 := by
    rw [pow_succ, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨hi.trans (Nat.le_ceil _), ?_, ?_⟩
  · push_cast
    exact le_trans (by linarith) (pow_le_pow_right₀ hu1 (by decide : 21 ≤ (25:ℕ)))
  · rw [← hm]
    exact le_trans (by linarith) (pow_le_pow_right₀ hu1 (by decide : 22 ≤ (100:ℕ)))

/-- u = m^(1/100), dimension ≤ u, frequency radius u^5. -/
theorem uniform_cf (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m)
    (hd : (Fintype.card ι:ℝ) ≤ u) (b : ι → Site m → ℝ)
    (hn : ∀ i, ∑ x, b i x ^ 2 = 1)
    (hb : ∀ i x, |b i x| ≤ flatBound m (u^10)) (ω : ι → ℝ)
    (hw : ∀ i, |ω i| ≤ u^5) :
    ‖phaseCF (combine b ω) - normalCF (∑ x, combine b ω x ^ 2)‖ ≤ exp (-(u^20)) := by
  have hp : 1 ≤ u := by linarith
  have h16 : 16 ≤ u^25 := by
    have := pow_le_pow_right₀ hp (show 1 ≤ (25:ℕ) by decide)
    linarith
  obtain ⟨hq,ht,hM⟩ := cutoff hu hm
  have hq' : 0 < ⌈u^20⌉₊ := by exact_mod_cast (show 0 < (⌈u^20⌉₊:ℝ) by linarith)
  refine (compare _ h16 (by rw [← pow_mul]; exact hm)
    (combine_bound (by linarith) hd hw hb) _ (by omega) (even_two_mul _) ht).trans ?_
  apply (cf_arithmetic hq (sum_nonneg (fun _ _ => sq_nonneg _))
    (small_ratio hu (variance_bound hn hp hd hw)) hM).trans
  exact exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))

end
end GP.Box
