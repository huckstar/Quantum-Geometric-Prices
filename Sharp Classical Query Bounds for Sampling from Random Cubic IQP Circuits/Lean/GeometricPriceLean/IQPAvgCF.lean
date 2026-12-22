import GeometricPriceLean.IQPAvgMoment
import GeometricPriceLean.IQPUniformCF

/-!
# Characteristic functions averaged over rows

For each row we compare the law on a cubic tape with a Gaussian whose
variance is the squared norm of that row. The variance may vary or vanish.
The proof averages the absolute error in each Taylor coefficient before
summing over degrees. A simultaneous pointwise moment bound on the rows
is therefore unnecessary.
-/

namespace GP.AvgCF
open GP.Cubic GP.Characteristic GP.Moments Real Finset
open scoped BigOperators
noncomputable section

variable {m : ℕ}

/-- Keep the individual moment errors until after the row average. -/
theorem expansion_difference (a b : ℕ → ℝ) (t : ℕ) :
    ‖expansion t a - expansion t b‖ ≤ ∑ j ∈ range t, |a j - b j| := by
  rw [expansion, expansion, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (coeff_bound _)

/-- Pointwise Taylor estimate with a separate error at the final even
degree, where we control the integral remainders by moments. -/
theorem pointwise (b : Site m → ℝ) (v : NNReal) (t : ℕ)
    (ht : 0 < t) (he : Even t) :
    ‖phaseCF b - normalCF v‖ ≤
      (∑ j ∈ range t, |moment b j - Wick.gaussian v j|) +
      (2 * Wick.gaussian v t + |moment b t - Wick.gaussian v t|) / ((t-1).factorial : ℝ) := by
  have hg := gaussian_error v t ht he
  rw [norm_sub_rev] at hg
  have htop : moment b t ≤ Wick.gaussian v t + |moment b t - Wick.gaussian v t| := by
    linarith only [le_abs_self (moment b t - Wick.gaussian v t)]
  have hp := (phase_error b t ht he).trans
    (div_le_div_of_nonneg_right htop (Nat.cast_nonneg (t-1).factorial))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (expansion t (moment b)) _).trans ?_
  refine (add_le_add hp ((norm_sub_le_norm_sub_add_norm_sub _
    (expansion t (Wick.gaussian v)) _).trans
      (add_le_add (expansion_difference _ _ _) hg))).trans_eq ?_
  ring

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- The hypothesis controls each degree separately in mean absolute error.
The expectations below remain outside the complex norm. -/
theorem compare_averaged (b : Ω → Site m → ℝ) (v : Ω → NNReal)
    (t : ℕ) (ht : 0 < t) (he : Even t) {δ : ℝ}
    (herr : ∀ j ≤ t, (𝔼 i, |moment (b i) j - Wick.gaussian (v i) j|) ≤ δ) :
    (𝔼 i, ‖phaseCF (b i) - normalCF (v i)‖) ≤
      (𝔼 i, ((t : ℝ) * δ + (2 * Wick.gaussian (v i) t + δ) / ((t-1).factorial : ℝ))) := by
  refine (Finset.expect_le_expect (s := univ) (fun i _ => pointwise (b i) (v i) t ht he)).trans ?_
  simp only [Finset.expect_add_distrib, ← Finset.expect_div,
    Finset.expect_sum_comm, Fintype.expect_const]
  refine add_le_add ?_ (div_le_div_of_nonneg_right (add_le_add le_rfl (herr t le_rfl))
    (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _j ∈ range t, δ :=
      Finset.sum_le_sum fun j hj => herr j (Finset.mem_range.mp hj).le
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem root_eq (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = (m : ℝ)) :
    Single.root m = u^25 := by
  have hp : 0 < u := by linarith
  apply (pow_left_inj₀ (by unfold Single.root; positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [Single.root_pow, ← pow_mul]
  exact hm.symm

/-- A finite uniform cutoff for rows with bounded variance. -/
theorem compare_of_moments (b : Ω → Site m → ℝ) (u : ℝ) (hu : 64 ≤ u)
    (hm : u^100 = (m : ℝ)) (hv : ∀ i, ∑ x, b i x ^ 2 ≤ u^12)
    (herr : ∀ j : ℕ, (j : ℝ) ≤ Single.root m / 2 →
      (𝔼 i, |moment (b i) j - Wick.gaussian (∑ x, b i x ^ 2) j|) ≤ exp (-(m : ℝ)/8)) :
    (𝔼 i, ‖phaseCF (b i) - normalCF (∑ x, b i x ^ 2)‖) ≤ exp (-(u^20)) := by
  let v : Ω → NNReal := fun i => ⟨∑ x, b i x ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  obtain ⟨hq, _, hM⟩ := Box.cutoff hu hm
  have ht' : (↑(2*⌈u^20⌉₊) : ℝ) ≤ Single.root m / 2 := by
    rw [root_eq u hu hm]
    have hu1 : 1 ≤ u := by linarith only [hu]
    have hl := Nat.ceil_lt_add_one (show 0 ≤ u^20 by positivity)
    have hf : 64 * u^20 ≤ u^21 := by
      rw [pow_succ, mul_comm (64:ℝ)]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    have hi := one_le_pow₀ hu1 (n := 20)
    have hg := pow_le_pow_right₀ hu1 (by decide : 21 ≤ (25:ℕ))
    push_cast
    linarith only [hl, hf, hi, hg]
  have hq' : 0 < ⌈u^20⌉₊ := by exact_mod_cast (show 0 < (⌈u^20⌉₊ : ℝ) by linarith only [hq])
  refine (compare_averaged b v (2 * ⌈u^20⌉₊) (by omega) (even_two_mul _)
    (fun j hj => herr j ((Nat.cast_le.mpr hj).trans ht'))).trans ?_
  apply Finset.expect_le Finset.univ_nonempty
  intro i _
  have hv' : (v i : ℝ) ≤ u^12 := hv i
  exact (Box.cf_arithmetic hq (v i).property (Box.small_ratio hu hv') hM).trans
    (Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _)))

/-- Averaged flatness through half the fourth root suffices for the
characteristic function comparison, without any pointwise row cutoff. -/
theorem compare (b : Ω → Site m → ℝ) (u : ℝ) (hu : 64 ≤ u)
    (hm : u^100 = (m : ℝ)) (hv : ∀ i, ∑ x, b i x ^ 2 ≤ u^12)
    (hb : ∀ t : ℕ, (t : ℝ) ≤ Single.root m / 2 →
       ∀ x, (𝔼 i, |b i x| ^ t) ≤ (flatBound m (Single.root m)) ^ t) :
    (𝔼 i, ‖phaseCF (b i) - normalCF (∑ x, b i x ^ 2)‖) ≤ exp (-(u^20)) := by
  have hs : 16 ≤ Single.root m := by
    rw [root_eq u hu hm]
    have hpow := pow_le_pow_right₀ (show 1 ≤ u by linarith) (by decide : 1 ≤ (25 : ℕ))
    rw [pow_one] at hpow
    linarith only [hpow, hu]
  refine compare_of_moments b u hu hm hv ?_
  intro t ht
  exact AvgMoment.bound b hs (Single.root_pow m) t (by linarith only [ht, hs]) (hb t ht)

end
end GP.AvgCF
