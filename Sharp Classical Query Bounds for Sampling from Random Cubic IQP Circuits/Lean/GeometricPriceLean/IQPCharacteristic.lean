import GeometricPriceLean.IQPGaussian
import GeometricPriceLean.IQPMomentRate
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# From cubic moments to characteristic functions

The Taylor polynomial is taken along the imaginary axis, so every
intermediate exponential has norm one. At a positive even truncation
order the remainder costs only an ordinary moment. This file compares
the full law of a uniform cubic tape to an actual Gaussian integral.
-/

namespace GP.Characteristic
open GP.Cubic GP.Moments Complex MeasureTheory Set
open ProbabilityTheory hiding moment
open scoped NNReal
noncomputable section

def phaseCF {m} (b : Site m → ℝ) : ℂ :=
  (∑ X, Complex.exp ((sumPhase b X : ℂ) * Complex.I)) / Fintype.card (Tape m)

def normalCF (v : ℝ) : ℂ := Complex.exp (-(v : ℂ)/2)

/-- The kth Fourier Taylor coefficient. -/
def coeff (k : ℕ) : ℂ := I^k / (k.factorial : ℂ)

def poly (t : ℕ) (z : ℝ) : ℂ :=
  ∑ k ∈ Finset.range t, coeff k * ((z^k : ℝ) : ℂ)

/-- Plug a sequence of real moments into the Taylor polynomial. -/
def expansion (t : ℕ) (a : ℕ → ℝ) : ℂ :=
  ∑ k ∈ Finset.range t, coeff k * (a k : ℂ)

private def path (z t : ℝ) := Complex.exp ((z : ℂ) * I * (t : ℂ))

private theorem path_smooth (z : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (path z) := by
  unfold path
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem path_deriv (z : ℝ) (k : ℕ) :
    iteratedDeriv k (path z) = fun t => ((z : ℂ) * I)^k * path z t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : HasDerivAt (path z) (path z t * ((z : ℂ) * I)) t := by
      have h := (((hasDerivAt_id' t).ofReal_comp.const_mul ((z : ℂ) * I)).cexp)
      simpa only [path, ofReal_one, mul_one] using h
    rw [(hd.const_mul _).deriv]
    ring

private theorem path_within (z : ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    iteratedDerivWithin k (path z) (Icc 0 1) t = ((z : ℂ) * I)^k * path z t := by
  have heq : iteratedDerivWithin k (path z) (Icc 0 1) t = iteratedDeriv k (path z) t := by
    unfold iteratedDerivWithin iteratedDeriv
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one)
      (path_smooth z k).contDiffAt ht]
  rw [heq, path_deriv]

/-- Uniform on the entire real axis. In particular the bound has no
exponential factor depending on the magnitude of the argument. -/
theorem taylor_error (z : ℝ) {t : ℕ} (ht : 0 < t) :
    ‖Complex.exp ((z : ℂ)*I) - poly t z‖ ≤ |z|^t / ((t-1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hp : taylorWithinEval (path z) k (Icc 0 1) 0 1 = poly (k+1) z := by
    rw [taylor_within_apply, poly]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [path_within _ _ (left_mem_Icc.mpr zero_le_one)]
    simp only [path, sub_zero, one_pow, mul_one, ofReal_zero, mul_zero, Complex.exp_zero,
      real_smul, ofReal_inv, ofReal_natCast, ofReal_pow, coeff]
    ring
  have h := taylor_mean_remainder_bound (n := k) (C := |z|^(k+1)) zero_le_one
    (path_smooth z _).contDiffOn (right_mem_Icc.mpr zero_le_one)
  have he := h (fun a ha => by
    rw [path_within z (k+1) ha, norm_mul, norm_pow]
    simp [path, Complex.norm_exp])
  rw [hp] at he
  simpa only [path, sub_zero, one_pow, mul_one, ofReal_one, Nat.succ_sub_one] using he

private theorem integrable_term (v : ℝ≥0) (k : ℕ) :
    Integrable (fun z : ℝ => coeff k * ((z^k : ℝ) : ℂ)) (gaussianReal 0 v) := by
  exact ((GP.Gaussian.integrable_pow v k).ofReal (𝕜 := ℂ)).const_mul _

theorem normalCF_integral (v : ℝ≥0) :
    normalCF v = ∫ z : ℝ, Complex.exp ((z : ℂ)*I) ∂gaussianReal 0 v := by
  have h := charFun_gaussianReal (μ := 0) (v := v) 1
  rw [charFun_apply_real] at h
  simpa only [normalCF, ofReal_one, ofReal_zero, one_mul, zero_mul, zero_sub, one_pow,
    mul_one, neg_div] using h.symm

theorem expansion_integral (v : ℝ≥0) (t : ℕ) :
    expansion t (Wick.gaussian v) = ∫ z : ℝ, poly t z ∂gaussianReal 0 v := by
  unfold poly expansion
  rw [integral_finset_sum _ (fun k _ => integrable_term v k)]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [integral_const_mul, integral_complex_ofReal, GP.Gaussian.moment]

/-- Remainder for the characteristic function of the actual Gaussian,
including the point mass when all weights cancel. -/
theorem gaussian_error (v : ℝ≥0) (t : ℕ) (ht0 : 0 < t) (hte : Even t) :
    ‖normalCF v - expansion t (Wick.gaussian v)‖ ≤
      Wick.gaussian v t / ((t-1).factorial : ℝ) := by
  have hi : Integrable (fun z : ℝ => Complex.exp ((z : ℂ)*I)) (gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).mono'
      (show Continuous (fun z : ℝ => Complex.exp ((z : ℂ)*I)) by fun_prop).aestronglyMeasurable
      (ae_of_all _ fun z => (norm_exp_ofReal_mul_I _).le)
  have hp : Integrable (poly t) (gaussianReal 0 v) :=
    integrable_finset_sum _ (fun k _ => integrable_term v k)
  rw [normalCF_integral, expansion_integral, ← integral_sub hi hp,
    ← GP.Gaussian.moment, ← integral_div]
  refine norm_integral_le_of_norm_le ((GP.Gaussian.integrable_pow v t).div_const _) ?_
  apply ae_of_all
  intro z
  rw [← hte.pow_abs z]
  exact taylor_error z ht0


variable {m : ℕ}

theorem expansion_tape (b : Site m → ℝ) (t : ℕ) :
    expansion t (moment b) =
      (∑ X, poly t (sumPhase b X)) / Fintype.card (Tape m) := by
  unfold expansion moment poly
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [ofReal_div, ofReal_sum, ofReal_natCast, ← Finset.mul_sum, mul_div_assoc]

/-- Remainder under a uniform input tape. -/
theorem phase_error (b : Site m → ℝ) (t : ℕ) (ht0 : 0 < t) (hte : Even t) :
    ‖phaseCF b - expansion t (moment b)‖ ≤ moment b t / ((t-1).factorial : ℝ) := by
  rw [phaseCF, expansion_tape, ← sub_div, ← Finset.sum_sub_distrib, norm_div, norm_natCast,
    moment, div_right_comm, Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro X _
  rw [← hte.pow_abs (sumPhase b X)]
  exact taylor_error _ ht0

theorem coeff_bound (k : ℕ) : ‖coeff k‖ ≤ 1 := by
  rw [coeff, norm_div, norm_pow, norm_I, one_pow, norm_natCast]
  have hk : 1 ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact div_le_one_of_le₀ hk (by positivity)

theorem expansion_bound (a b : ℕ → ℝ) {δ : ℝ} (t : ℕ)
    (h : ∀ j < t, |a j - b j| ≤ δ) :
    ‖expansion t a - expansion t b‖ ≤ t * δ := by
  rw [expansion, expansion, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range t, δ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_sub, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (coeff_bound _)).trans
        (h j (Finset.mem_range.mp hj))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]


/-- A deterministic finite estimate. All errors through degree t are
bounded by δ, and the Taylor remainder uses the last (even) moment. -/
theorem compare_moments (b : Site m → ℝ) (v : ℝ≥0) (t : ℕ)
    (ht0 : 0 < t) (hte : Even t) {δ : ℝ}
    (h : ∀ j ≤ t, |moment b j - Wick.gaussian v j| ≤ δ) :
    ‖phaseCF b - normalCF v‖ ≤
      t * δ + (2 * Wick.gaussian v t + δ) / ((t-1).factorial : ℝ) := by
  have ha := phase_error b t ht0 hte
  have hg := gaussian_error v t ht0 hte
  rw [norm_sub_rev] at hg
  have hc := expansion_bound (moment b) (Wick.gaussian v) t
    (fun j hj => h j hj.le)
  have hm := (abs_le.mp (h t le_rfl)).2
  have htop : moment b t ≤ Wick.gaussian v t + δ := by linarith only [hm]
  have hd := div_le_div_of_nonneg_right htop
    (Nat.cast_nonneg (t-1).factorial : (0 : ℝ) ≤ (t-1).factorial)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (expansion t (moment b)) _).trans ?_
  refine (add_le_add (ha.trans hd) ((norm_sub_le_norm_sub_add_norm_sub _
    (expansion t (Wick.gaussian v)) _).trans (add_le_add hc hg))).trans_eq ?_
  ring

/-- Uniform comparison for arbitrary deterministic combinations of
weights on a cubic tape. Both the order and the logarithmic excess
over flatness can grow up to the fourth root of m. -/
theorem compare (b : Site m → ℝ) {s : ℝ} (hs : 16 ≤ s) (hm : s^4 = m)
    (hb : ∀ x, |b x| ≤ flatBound m s) (t : ℕ) (ht0 : 0 < t) (hte : Even t)
    (ht : (t : ℝ) ≤ s) :
    ‖phaseCF b - normalCF (∑ x, b x^2)‖ ≤
      t * Real.exp (-(m:ℝ)/8) +
      (2 * Wick.gaussian (∑ x, b x^2) t + Real.exp (-(m:ℝ)/8)) /
        ((t-1).factorial : ℝ) := by
  let v : ℝ≥0 := ⟨∑ x, b x^2, Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩
  refine compare_moments b v t ht0 hte ?_
  intro j hj
  exact uniform_moment_error b hs hm hb j ((Nat.cast_le.mpr hj).trans ht)

end
end GP.Characteristic
