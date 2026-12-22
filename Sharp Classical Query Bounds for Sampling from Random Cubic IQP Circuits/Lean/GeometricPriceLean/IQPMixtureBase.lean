import GeometricPriceLean.IQPGaussian

/-! Gaussian kernels normalized relative to the standard Gaussian law. -/
noncomputable section
namespace GP.Mixture
open MeasureTheory ProbabilityTheory
open scoped NNReal

def kernel (c : ℝ) (v : ℝ≥0) (x : ℝ) :=
  Real.exp (-((x-c)^2)/(2*(v:ℝ)))

def normFactor (c : ℝ) (v : ℝ≥0) :=
  ∫ z, kernel c v z ∂gaussianReal 0 1

def bump (c : ℝ) (v : ℝ≥0) (x : ℝ) :=
  kernel c v x / normFactor c v

theorem kernel_pos (c : ℝ) (v : ℝ≥0) (x : ℝ) : 0 < kernel c v x :=
  Real.exp_pos _

theorem kernel_le (c : ℝ) (v : ℝ≥0) (x : ℝ) : kernel c v x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

theorem kernel_continuous (c : ℝ) (v : ℝ≥0) : Continuous (kernel c v) := by
  unfold kernel
  fun_prop

theorem kernel_integrable (c : ℝ) (v : ℝ≥0) : Integrable (kernel c v) (gaussianReal 0 1) := by
  refine (integrable_const (1:ℝ)).mono' (kernel_continuous _ _).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos _ _ _)]
  exact kernel_le c v x

theorem normFactor_pos (c : ℝ) (v : ℝ≥0) : 0 < normFactor c v := by
  rw [normFactor, integral_pos_iff_support_of_nonneg
    (fun x => (kernel_pos c v x).le) (kernel_integrable c v)]
  have huniv : Function.support (kernel c v) = Set.univ :=
    Set.eq_univ_of_forall fun x => (kernel_pos c v x).ne'
  simp [huniv]

theorem normFactor_le (c : ℝ) (v : ℝ≥0) : normFactor c v ≤ 1 := by
  have h := integral_mono (kernel_integrable c v) (integrable_const (1:ℝ))
    (show kernel c v ≤ fun _ => 1 from kernel_le c v)
  simpa [normFactor] using h

theorem bump_pos (c : ℝ) (v : ℝ≥0) (x : ℝ) : 0 < bump c v x :=
  div_pos (kernel_pos _ _ _) (normFactor_pos _ _)

theorem bump_le (c : ℝ) (v : ℝ≥0) (x : ℝ) : bump c v x ≤ (normFactor c v)⁻¹ := by
  rw [bump, ← one_div]
  exact div_le_div_of_nonneg_right (kernel_le c v x) (normFactor_pos _ _).le

theorem bump_integrable (c : ℝ) (v : ℝ≥0) : Integrable (bump c v) (gaussianReal 0 1) :=
  (kernel_integrable c v).div_const _

theorem bump_mean (c : ℝ) (v : ℝ≥0) : (∫ z, bump c v z ∂gaussianReal 0 1) = 1 := by
  unfold bump
  rw [integral_div]
  exact div_self (normFactor_pos c v).ne'

end GP.Mixture
