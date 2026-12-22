import GeometricPriceLean.IQPCharacterAverage
import Mathlib.Data.Complex.ExponentialBounds

/-! A cosine test against all Gaussian shifts and all variances near one. -/

noncomputable section
namespace GP.CosShift
open MeasureTheory ProbabilityTheory



private def wave (v c x : ℝ) :=
  Complex.exp (((2*(c + Real.sqrt v * x) : ℝ) : ℂ)*Complex.I)

private theorem wave_int (v c : ℝ) :
    Integrable (wave v c) (gaussianReal 0 1) := by
  have hc : Continuous (wave v c) := by unfold wave; fun_prop
  exact (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

private theorem wave_mean (v c : ℝ) (hv : 0 ≤ v) :
    (∫ x, wave v c x ∂gaussianReal 0 1) =
      Complex.exp (((2*c : ℝ) : ℂ)*Complex.I) * (Real.exp (-2*v) : ℂ) := by
  have he (x : ℝ) : wave v c x =
      Complex.exp (((2*c : ℝ) : ℂ)*Complex.I) *
      Complex.exp (((2*Real.sqrt v : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    rw [wave,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, ← charFun_apply_real, charFun_gaussianReal,Complex.ofReal_exp]
  congr 2
  have hs : (2*Real.sqrt v)^2 = 4*v := by rw [mul_pow,Real.sq_sqrt hv];ring
  rw [← Complex.ofReal_pow, hs]
  push_cast
  ring

theorem exact_shift (v c : ℝ) (hv : 0 ≤ v) :
    Pisier.K v (fun x => (1 - Real.cos (2*x))/2) c =
      (1 - Real.cos (2*c) * Real.exp (-2*v))/2 := by
  have hc : Integrable (fun x => Real.cos (2*(c+Real.sqrt v*x))) (gaussianReal 0 1) := by
    apply (integrable_const (1:ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hs : (∫ x, (wave v c x).re ∂gaussianReal 0 1) =
      (∫ x, wave v c x ∂gaussianReal 0 1).re := integral_re (wave_int v c)
  rw [wave_mean v c hv,Complex.mul_re] at hs
  simp only [wave,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero] at hs
  rw [Pisier.K,integral_div,integral_sub (integrable_const _) hc,integral_const,
    measureReal_univ_eq_one,one_smul,hs]

theorem shift (v c : ℝ) (hv : 0 ≤ v) :
    Pisier.K v (fun x => (1 - Real.cos (2*x))/2) c ≤ (1 + Real.exp (-2*v))/2 := by
  rw [exact_shift v c hv]
  linarith only [mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (2*c))
    (Real.exp_pos (-2*v)).le]

theorem gap (v c : ℝ) (hv : 99/100 ≤ v) :
    Pisier.K v (fun x => (1 - Real.cos (2*x))/2) c ≤
      (1 + 3 * Real.exp (-2))/2 - 13/100 := by
  have he : Real.exp 2 ≤ 15/2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlo : 2/15 ≤ Real.exp (-2) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    norm_num
    exact he
  have h₁ : Real.exp (-2*v) ≤ Real.exp (-2) * (50/49) := by
    refine (Real.exp_le_exp.mpr (show -2*v ≤ -2 + 1/50 by linarith only [hv])).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 1/50) (by norm_num)).trans_eq (by norm_num))
      (Real.exp_pos _).le
  linarith only [shift v c (by linarith only [hv]),h₁,hlo]

end GP.CosShift
