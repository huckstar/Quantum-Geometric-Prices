import GeometricPriceLean.IQPCharacterAverage
import GeometricPriceLean.IQPGaussian

/-!
# A uniform estimate for a change of variance

We couple both Gaussian scores to the same standard normal variable.
The resulting modulus is independent of the shift.
-/

noncomputable section
namespace GP.Spread
open MeasureTheory ProbabilityTheory


/-- Changing variance costs at most the change in standard deviation times
the Lipschitz constant and the first absolute Gaussian moment. -/
theorem variance_modulus {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hr : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hl : ∀ x y, |g x - g y| ≤ L * |x-y|)
    (v w c : ℝ) :
    |Pisier.K v g c - Pisier.K w g c| ≤
      L * |Real.sqrt v - Real.sqrt w| * ∫ x : ℝ, |x| ∂gaussianReal 0 1 := by
  have hc : LipschitzWith ⟨L, hL.le⟩ g := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    simpa only [Real.dist_eq] using hl
  have hi (s : ℝ) : Integrable (fun x => g (c + Real.sqrt s * x)) (gaussianReal 0 1) := by
    have hg := hc.continuous
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    refine ae_of_all _ (fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hr _).1]
    exact (hr _).2
  have hx : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
    simpa only [pow_one] using (GP.Gaussian.integrable_pow 1 1).abs
  unfold Pisier.K
  rw [← integral_sub (hi v) (hi w), ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hx.const_mul _) (ae_of_all _ ?_)
  intro x
  rw [Real.norm_eq_abs]
  simpa only [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, mul_assoc] using
    hl (c + Real.sqrt v * x) (c + Real.sqrt w * x)

/-- Continuity in the variance is uniform over all shifts c. -/
theorem near_variance {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hr : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hl : ∀ x y, |g x - g y| ≤ L * |x-y|)
    (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, |v - w| ≤ δ →
      ∀ c, |Pisier.K v g c - Pisier.K w g c| ≤ ε := by
  let M := ∫ x : ℝ, |x| ∂gaussianReal 0 1
  let F := fun v => L * |Real.sqrt v - Real.sqrt w| * M
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨r, hrpos, hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := w)) ε hε
  refine ⟨r/2, half_pos hrpos, ?_⟩
  intro v hv c
  have h := hclose (x := v) (by rw [Real.dist_eq]; exact hv.trans_lt (half_lt_self hrpos))
  rw [Real.dist_eq, show F w = 0 by simp [F], sub_zero] at h
  exact (variance_modulus hL hr hl v w c).trans ((le_abs_self (F v)).trans h.le)

/-- The one-sided estimate at the quarter-variance threshold. -/
theorem near {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hr : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hl : ∀ x y, |g x - g y| ≤ L * |x-y|)
    {ε : ℝ} (heps : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ, 1/4 - δ ≤ v → v ≤ 1/4 →
      ∀ c, Pisier.K v g c ≤ Pisier.K (1/4) g c + ε := by
  obtain ⟨δ, hδ, hd⟩ := near_variance hL hr hl (1/4) heps
  refine ⟨δ, hδ, ?_⟩
  intro v hv hv' c
  have h := (abs_sub_le_iff.mp (hd v (by rw [abs_le]; constructor <;> linarith) c)).1
  linarith only [h]

end GP.Spread
