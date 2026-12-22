import GeometricPriceLean.IQPBox
import GeometricPriceLean.IQPCharacteristic
import GeometricPriceLean.IQPSmoothing

/-!
# The joint reference law for the simultaneous Gaussian comparison

Start with one independent standard real Gaussian per phase-table site.
Apply the coefficient matrix to the same vector of site variables for
every row. The resulting law may be singular. Its transform and all
one-dimensional projections are computed without inverting a covariance
matrix.
-/

noncomputable section

namespace GP.Reference

open GP.Cubic GP.Characteristic GP.Box GP.Smoothing
open MeasureTheory ProbabilityTheory Complex
open scoped NNReal

variable {m : ℕ} {ι : Type} [Fintype ι]

/-- The source of independent site variables. -/
def source (m : ℕ) : Measure (Site m → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

instance source_probability (m : ℕ) : IsProbabilityMeasure (source m) := by
  unfold source
  infer_instance

/-- All rows act on a single sample from the source. -/
def rows (b : ι → Site m → ℝ) (z : Site m → ℝ) (i : ι) : ℝ :=
  ∑ x, b i x * z x

omit [Fintype ι] in
theorem rows_continuous (b : ι → Site m → ℝ) : Continuous (rows b) := by
  unfold rows
  fun_prop

def law (b : ι → Site m → ℝ) : Measure (ι → ℝ) :=
  (source m).map (rows b)

omit [Fintype ι] in
instance law_probability (b : ι → Site m → ℝ) : IsProbabilityMeasure (law b) :=
  isProbabilityMeasure_map (rows_continuous b).aemeasurable

theorem rows_dot (b : ι → Site m → ℝ) (ω : ι → ℝ) (z : Site m → ℝ) :
    ∑ i, ω i * rows b z i = ∑ x, combine b ω x * z x := by
  unfold rows combine
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem one_dim (a : ℝ) :
    (∫ t : ℝ, Complex.exp ((a : ℂ) * (t : ℂ) * I) ∂gaussianReal 0 1) =
      Complex.exp (-((a : ℂ) ^ 2) / 2) := by
  rw [← charFun_apply_real, charFun_gaussianReal]
  simp [neg_div]

/-- The site-wise product integral evaluates to a single normal
characteristic function at variance equal to the squared Euclidean norm. -/
theorem source_transform (a : Site m → ℝ) :
    transform (source m) a = normalCF (∑ x, a x ^ 2) := by
  unfold transform source normalCF
  simp_rw [ofReal_sum, ofReal_mul, Finset.sum_mul, Complex.exp_sum]
  rw [pi_integral _ (fun i t => Complex.exp ((a i : ℂ) * (t : ℂ) * I))]
  simp_rw [one_dim, ← Complex.exp_sum, ofReal_pow, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The covariance quadratic form is valid for every direction,
including directions whose variance is zero. -/
theorem transform_law (b : ι → Site m → ℝ) (ω : ι → ℝ) :
    transform (law b) ω = normalCF (∑ x, combine b ω x ^ 2) := by
  have hc : Continuous (fun z : ι → ℝ =>
      Complex.exp (((∑ i, ω i * z i : ℝ) : ℂ) * I)) := by fun_prop
  unfold transform law
  rw [integral_map (rows_continuous b).aemeasurable hc.aestronglyMeasurable]
  simp_rw [rows_dot]
  exact source_transform (combine b ω)

/-- Every projection has its Gaussian law. A zero variance gives the
point mass at zero, as in the scalar characteristic-function argument. -/
theorem projection (b : ι → Site m → ℝ) (ω : ι → ℝ) (v : ℝ≥0)
    (hv : ∑ x, combine b ω x ^ 2 = (v : ℝ)) :
    (law b).map (fun z => ∑ i, ω i * z i) = gaussianReal 0 v := by
  have hc : Continuous (fun z : ι → ℝ => ∑ i, ω i * z i) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  have hw : Continuous (fun z : ℝ => Complex.exp ((t : ℂ) * (z : ℂ) * I)) := by fun_prop
  rw [charFun_apply_real, integral_map hc.aemeasurable hw.aestronglyMeasurable,
    charFun_gaussianReal]
  have hlin (z : ι → ℝ) : (t : ℂ) * ((∑ i, ω i * z i : ℝ) : ℂ) =
      ((∑ i, (t * ω i) * z i : ℝ) : ℂ) := by
    rw [← ofReal_mul, Finset.mul_sum]
    simp_rw [mul_assoc]
  simp_rw [hlin]
  change transform (law b) (fun i => t * ω i) = _
  rw [transform_law]
  have hscale (x : Site m) : combine b (fun i => t * ω i) x = t * combine b ω x := by
    unfold combine
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
  simp_rw [hscale, mul_pow, ← Finset.mul_sum, hv]
  unfold normalCF
  push_cast
  congr 1
  ring

/-- Any row of squared norm one has the standard normal marginal.
This does not require the other rows to be orthogonal to it. -/
theorem marginal (b : ι → Site m → ℝ) (i : ι) (hi : ∑ x, b i x ^ 2 = 1) :
    (law b).map (fun z => z i) = gaussianReal 0 1 := by
  classical
  let ω : ι → ℝ := fun j => if i = j then 1 else 0
  have hs (z : ι → ℝ) : ∑ j, ω j * z j = z i := by
    simp [ω, ite_mul]
  have hv : ∑ x, combine b ω x ^ 2 = ((1 : ℝ≥0) : ℝ) := by
    simp [combine, ω, ite_mul, hi]
  simpa only [hs] using projection b ω 1 hv

end GP.Reference
