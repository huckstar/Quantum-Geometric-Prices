import GeometricPriceLean.IQPGaussian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The cosine test for amplitude-biased samples

One integration by parts expresses the weighted cosine moment at
frequency two in terms of the ordinary Gaussian characteristic function.
-/

noncomputable section
namespace GP.CosTest
open MeasureTheory ProbabilityTheory

def g (x : ℝ) := (1 - Real.cos (2*x))/2

theorem range (x : ℝ) : 0 ≤ g x ∧ g x ≤ 1 := by
  unfold g
  constructor <;> linarith [Real.cos_le_one (2*x), Real.neg_one_le_cos (2*x)]

theorem lipschitz (x y : ℝ) : |g x - g y| ≤ 1 * |x-y| := by
  have he : g x - g y = Real.sin (x+y) * Real.sin (x-y) := by
    unfold g
    have h := Real.cos_sub_cos (2*x) (2*y)
    rw [show (2*x+2*y)/2 = x+y by ring, show (2*x-2*y)/2 = x-y by ring] at h
    linarith only [h]
  rw [he, abs_mul]
  exact mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one

private theorem gaussian_cos :
    (∫ x : ℝ, Real.cos (2*x) ∂gaussianReal 0 1) = Real.exp (-2) := by
  let w (x : ℝ) := Complex.exp (((2*x : ℝ) : ℂ) * Complex.I)
  have hc : Continuous w := by unfold w; fun_prop
  have hi : Integrable w (gaussianReal 0 1) := by
    refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have hcf : (∫ x, w x ∂gaussianReal 0 1) = (Real.exp (-2) : ℂ) := by
    unfold w
    simp_rw [Complex.ofReal_mul]
    rw [← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    norm_num
  have h := integral_re hi
  rw [hcf] at h
  change (∫ x : ℝ, (w x).re ∂gaussianReal 0 1) = (Real.exp (-2) : ℂ).re at h
  simpa only [w, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using h

private def factor (x : ℝ) := 2 * Real.sin (2*x) - Real.cos (2*x) * x

private def correction (x : ℝ) := Real.cos (2*x) * (x^2 + 3)

private theorem derivative (x : ℝ) :
    HasDerivAt (fun y => gaussianPDFReal 0 1 y * factor y)
      (gaussianPDFReal 0 1 x * correction x) x := by
  have hid := hasDerivAt_id' x
  have ht := hid.const_mul 2
  have hf := (ht.sin.const_mul 2).sub (ht.cos.mul hid)
  have hd := (((hid.pow 2).neg.div_const 2).exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, factor, correction]
  convert hd.mul hf using 1
  norm_num
  ring

private theorem density_int {f : ℝ → ℝ} (h : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
    using h

private theorem factor_int : Integrable factor (gaussianReal 0 1) := by
  have hs : Integrable (fun x : ℝ => Real.sin (2*x)) (gaussianReal 0 1) := by
    refine (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have hx : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
    simpa using GP.Gaussian.integrable_pow 1 1
  exact (hs.const_mul 2).sub (hx.bdd_mul
    (f := fun x => Real.cos (2*x)) (Continuous.aestronglyMeasurable (by fun_prop))
    ⟨1, fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _⟩)

private theorem cos_int {f : ℝ → ℝ} (h : Integrable f (gaussianReal 0 1)) :
    Integrable (fun x => Real.cos (2*x) * f x) (gaussianReal 0 1) :=
  h.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
    ⟨1, fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _⟩

private theorem weighted_cos :
    (∫ x : ℝ, Real.cos (2*x) * x^2 ∂gaussianReal 0 1) = -3 * Real.exp (-2) := by
  have hf : Integrable correction (gaussianReal 0 1) :=
    cos_int ((GP.Gaussian.integrable_pow 1 2).add (integrable_const 3))
  have h : (∫ x, correction x ∂gaussianReal 0 1) = 0 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact integral_eq_zero_of_hasDerivAt_of_integrable derivative (density_int hf)
      (density_int factor_int)
  simp only [correction, mul_add] at h
  rw [integral_add (cos_int (GP.Gaussian.integrable_pow 1 2)) (cos_int (integrable_const 3)),
    integral_mul_const, gaussian_cos] at h
  linarith only [h]

theorem ideal : (∫ z, g z * z^2 ∂gaussianReal 0 1) = (1 + 3 * Real.exp (-2))/2 := by
  have h (x : ℝ) : g x * x^2 = (x^2 - Real.cos (2*x)*x^2)/2 := by unfold g; ring
  simp_rw [h]
  rw [integral_div, integral_sub (GP.Gaussian.integrable_pow 1 2)
    (cos_int (GP.Gaussian.integrable_pow 1 2)), weighted_cos, GP.Gaussian.moment]
  norm_num [GP.Wick.gaussian]

end GP.CosTest
