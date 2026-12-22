import GeometricPriceLean.IQPMixtureBase

/-!
# Smoothing the squared density

Convolving t² truncated to (−A,A] with a narrow Gaussian gives a positive
mixture of translated Gaussian kernels. A pointwise tail estimate compares
it with the quadratic on the smaller interval [1−A,A−1].
-/

noncomputable section
namespace GP.Mixture
open MeasureTheory ProbabilityTheory
open scoped NNReal
def scale (v : ℝ≥0) : ℝ := (Real.sqrt (2 * Real.pi * (v:ℝ)))⁻¹

def smoothed (A : ℝ) (v : ℝ≥0) (x : ℝ) :=
  ∫ t in -A..A, (t^2 * scale v) * kernel t v x

theorem scale_pos {v : ℝ≥0} (hv : 0 < v) : 0 < scale v := by
  have h : (0:ℝ) < v := NNReal.coe_pos.mpr hv
  unfold scale
  positivity

private theorem smooth_eq {v : ℝ≥0} (hv : 0 < v) {A : ℝ} (ha : 0 < A) (x : ℝ) :
    smoothed A v x =
      ∫ z : ℝ, (Set.Ioc (-A) A).indicator (fun t => t^2) (x+z) ∂gaussianReal 0 v := by
  have hm : Measurable ((Set.Ioc (-A) A).indicator (fun t : ℝ => t^2)) :=
    (measurable_id.pow_const 2).indicator measurableSet_Ioc
  erw [← integral_map (φ := fun z : ℝ => x+z) (measurable_id.const_add x).aemeasurable hm.aestronglyMeasurable,
    gaussianReal_map_const_add, zero_add, integral_gaussianReal_eq_integral_smul hv.ne',
    smoothed, intervalIntegral.integral_of_le (by linarith : -A ≤ A),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Set.Ioc (-A) A
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul, gaussianPDFReal,
      kernel, scale, show (x-t)^2 = (t-x)^2 by ring]
    ring
  · rw [Set.indicator_of_not_mem h, Set.indicator_of_not_mem h, smul_zero]

private theorem quad_integrable (v : ℝ≥0) (x : ℝ) :
    Integrable (fun z : ℝ => (x+z)^2) (gaussianReal 0 v) := by
  have he (z : ℝ) : (x+z)^2 = x^2 + (2*x)*z^1 + z^2 := by ring
  simp_rw [he]
  exact ((integrable_const _).add ((Gaussian.integrable_pow _ 1).const_mul _)).add
    (Gaussian.integrable_pow _ 2)

private theorem quad_integral (v : ℝ≥0) (x : ℝ) :
    (∫ z : ℝ, (x+z)^2 ∂gaussianReal 0 v) = x^2 + (v:ℝ) := by
  have he (z : ℝ) : (x+z)^2 = x^2 + (2*x)*z^1 + z^2 := by ring
  simp_rw [he]
  have hi := (Gaussian.integrable_pow v 1).const_mul (2*x)
  erw [integral_add ((integrable_const (x^2)).add hi) (Gaussian.integrable_pow _ 2),
    integral_add (integrable_const _) hi, integral_const_mul (2*x) (fun z => z^1), Gaussian.moment,
    Gaussian.moment]
  norm_num [Wick.gaussian]

private theorem cut_int (v : ℝ≥0) (A x : ℝ) :
    Integrable (fun z : ℝ =>
      (Set.Ioc (-A) A).indicator (fun t => t^2) (x+z)) (gaussianReal 0 v) := by
  have he : (fun z : ℝ => (Set.Ioc (-A) A).indicator (fun t => t^2) (x+z)) =
      ((fun z : ℝ => x+z) ⁻¹' Set.Ioc (-A) A).indicator (fun z => (x+z)^2) := by
    ext z
    simp only [Set.indicator, Set.mem_preimage]
  rw [he]
  exact (quad_integrable v x).indicator ((measurable_id.const_add x) measurableSet_Ioc)

theorem upper {v : ℝ≥0} (hv : 0 < v) {A : ℝ} (ha : 0 < A) (x : ℝ) :
    smoothed A v x ≤ x^2 + (v:ℝ) := by
  rw [smooth_eq hv ha, ← quad_integral]
  refine integral_mono (cut_int v A x) (quad_integrable v x) fun z => ?_
  by_cases h : x+z ∈ Set.Ioc (-A) A
  · exact le_of_eq (Set.indicator_of_mem h _)
  · rw [Set.indicator_of_not_mem h]; exact sq_nonneg _

private theorem below_point {A x : ℝ} (ha : 0 < A) (hx : |x| ≤ A-1) (z : ℝ) :
    (x+z)^2 - A^2*z^2 ≤ (Set.Ioc (-A) A).indicator (fun t => t^2) (x+z) := by
  by_cases h : x+z ∈ Set.Ioc (-A) A
  · rw [Set.indicator_of_mem h]
    exact sub_le_self _ (by positivity)
  rw [Set.indicator_of_not_mem h, sub_nonpos, ← mul_pow]
  have hl : 1 ≤ |z| := by
    by_contra! hlt
    have : |x+z| < A := (abs_add_le x z).trans_lt (by linarith)
    exact h ⟨(abs_lt.mp this).1,(abs_lt.mp this).2.le⟩
  have hlin : |x+z| ≤ |A*z| := by
    rw [abs_mul, abs_of_pos ha]
    exact (abs_add_le _ _).trans (by nlinarith [abs_nonneg x])
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlin 2

theorem lower {v : ℝ≥0} (hv : 0 < v) {A x : ℝ} (ha : 0 < A) (hx : |x| ≤ A-1) :
    x^2 - A^2 * (v:ℝ) ≤ smoothed A v x := by
  rw [smooth_eq hv ha]
  have hi := (Gaussian.integrable_pow v 2).const_mul (A^2)
  have h := integral_mono ((quad_integrable v x).sub hi) (cut_int v A x)
    (fun z => below_point ha hx z)
  erw [integral_sub (quad_integrable v x) hi, quad_integral, integral_const_mul,
      Gaussian.moment] at h
  simp [Wick.gaussian] at h
  linarith only [h,v.coe_nonneg]

end GP.Mixture
