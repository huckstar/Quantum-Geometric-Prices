import GeometricPriceLean.IQPDualBase
import GeometricPriceLean.IQPQuarter
import GeometricPriceLean.IQPMixtureGrid
import Mathlib.Data.Real.Pi.Bounds

/-! Bounded Lipschitz densities for the target and shifted quarter-variance laws. -/
noncomputable section
namespace GP.DualTest
open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem Z_ge : 1 ≤ Variation.Z := by
  apply Real.le_sqrt_of_sq_le
  linarith only [Real.pi_gt_three]

private theorem d_weight (x : ℝ) :
    HasDerivAt Target.weight ((x*(2-x^2))*Real.exp (-(x^2)/2)) x := by
  unfold Target.weight
  have hx := (hasDerivAt_id' x).pow 2
  convert hx.mul ((hx.neg.div_const 2).exp) using 1
  ring

private theorem d_bound (x : ℝ) :
    ‖(x*(2-x^2))*Real.exp (-(x^2)/2)‖ ≤ 4 := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),neg_div,
    Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he := Real.add_one_le_exp (x^2/4)
  have hx : |x| ≤ Real.exp (x^2/4) := by
    linarith only [he,sq_nonneg (|x|-2),sq_abs x]
  have hy : |2-x^2| ≤ 4 * Real.exp (x^2/4) := by
    rw [abs_le]
    constructor <;> linarith only [he,sq_nonneg x]
  refine (mul_le_mul hx hy (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, show x^2/4+x^2/4=x^2/2 by ring]

theorem good_p : Good p := by
  have hi : Integrable Target.weight := Moment.integrable_density
  have hn : (∫ x, Target.weight x) = Variation.Z := Moment.normalizing
  refine ⟨Target.density_nonneg,hi.div_const _,?_,⟨4 / Variation.Z,
    div_pos (by norm_num) Target.Z_pos,?_⟩,?_⟩
  · simp only [p,integral_div,hn,div_self Target.Z_pos.ne']
  · intro x y
    have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (d_weight z).hasDerivWithinAt) (fun z _ => d_bound z)
      (Set.mem_univ y) (Set.mem_univ x)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
    rw [p,p,← sub_div,abs_div,abs_of_pos Target.Z_pos,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h Target.Z_pos.le
  · intro x
    have hw : Target.weight x ≤ 2 := by
      rw [Target.weight,neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (x^2/2)]
    exact (div_le_iff₀ Target.Z_pos).mpr (by linarith only [hw,Z_ge])

private theorem q_kernel (c x : ℝ) :
    q c x = (2/Variation.Z) * Mixture.kernel x (1/4) c := by
  have h : Real.sqrt (2 * Real.pi * (1/4)) = Variation.Z / 2 := by
    rw [← div_eq_mul_one_div,Real.sqrt_div (by positivity),
      show Real.sqrt 4 = 2 from by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
    rfl
  rw [q,gaussianPDFReal,Mixture.kernel]
  push_cast
  rw [h,inv_div,show (x-c)^2=(c-x)^2 by ring]

theorem good_q (c : ℝ) : Good (q c) := by
  have hp : (0:ℝ) < 2 / Variation.Z := div_pos (by norm_num) Target.Z_pos
  have hv : (0:ℝ≥0) < 1/4 := by positivity
  refine ⟨gaussianPDFReal_nonneg _ _,integrable_gaussianPDFReal _ _,
    integral_gaussianPDFReal_eq_one _ hv.ne',⟨2/Variation.Z * 6,by positivity,?_⟩,?_⟩
  · intro x y
    have hh := Mixture.kernel_lipschitz hv x y c
    rw [q_kernel,q_kernel,← mul_sub,abs_mul,abs_of_pos hp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    norm_num at hh ⊢
    exact hh
  · intro x
    rw [q_kernel]
    refine (mul_le_of_le_one_right hp.le (Mixture.kernel_le _ _ _)).trans ?_
    exact (div_le_iff₀ Target.Z_pos).mpr (by linarith only [Z_ge])

theorem q_eq (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ) :
    (∫ x, g x * q c x) = Pisier.K (1/4) g c := by
  rw [Quarter.smooth_eq hg.measurable,
    integral_gaussianReal_eq_integral_smul (by positivity : (1/4:ℝ≥0) ≠ 0)]
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

theorem p_eq (g : ℝ → ℝ) :
    (∫ x, g x * p x) = ∫ z, g z * z^2 ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,gaussianPDFReal,p,Target.weight,Variation.Z]
  simp only [NNReal.coe_one,mul_one,sub_zero]
  ring

end GP.DualTest
