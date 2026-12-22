import GeometricPriceLean.IQPRotationBase
import GeometricPriceLean.IQPSmoothing

/-!
# Orthogonal rotations preserve a pair of independent standard Gaussian vectors

The proof factors the ordinary characteristic function over the individual
coordinates. A continuous nondegenerate bilinear pairing identifies the law,
without requiring the sup norm of a function space to come from an inner product.
-/

noncomputable section
namespace GP.Pisier
open MeasureTheory ProbabilityTheory Complex Real BoundedContinuousFunction
open scoped NNReal ENNReal

variable {ι : Type} [Fintype ι]


private abbrev V (ι : Type) := (ι → ℝ) × (ι → ℝ)

private def pair (x y : V ι) : ℝ :=
  (∑ i, y.1 i * x.1 i) + (∑ i, y.2 i * x.2 i)

private def dot : V ι →ₗ[ℝ] V ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ pair
    (by intros; simp [pair, mul_add, Finset.sum_add_distrib]; ring)
    (by intros; simp [pair, mul_left_comm, Finset.mul_sum, mul_add])
    (by intros; simp [pair, add_mul, Finset.sum_add_distrib]; ring)
    (by intros; simp [pair, mul_assoc, Finset.mul_sum, mul_add])

private theorem separates (v : V ι) (hv : v ≠ 0) : dot v ≠ 0 := by
  classical
  intro hzero
  apply hv
  have h (w : V ι) : pair v w = 0 := by
    change dot v w = 0
    rw [hzero]
    rfl
  ext i
  · simpa [pair, Pi.single_apply, ite_mul] using h (Pi.single i 1, 0)
  · simpa [pair, Pi.single_apply, ite_mul] using h (0, Pi.single i 1)

private theorem dot_continuous : Continuous (fun p : V ι × V ι => dot p.1 p.2) := by
  change Continuous (fun p : V ι × V ι => pair p.1 p.2)
  unfold pair
  fun_prop


private def wave (w z : V ι) : ℂ := Complex.exp ((pair z w : ℂ) * I)

private def vectorWave (w z : ι → ℝ) : ℂ :=
  Complex.exp (((∑ i, w i * z i : ℝ) : ℂ) * I)

private theorem one_dim (a : ℝ) :
    (∫ t : ℝ, Complex.exp ((a : ℂ) * (t : ℂ) * I) ∂gaussianReal 0 1) =
      Complex.exp (-((a : ℂ) ^ 2) / 2) := by
  rw [← charFun_apply_real, charFun_gaussianReal]
  simp [neg_div]

private theorem vector_transform (a : ι → ℝ) :
    (∫ z, vectorWave a z ∂standard ι) = Complex.exp (-((∑ i, a i ^ 2 : ℝ) : ℂ) / 2) := by
  unfold vectorWave standard
  simp_rw [ofReal_sum, ofReal_mul, Finset.sum_mul, Complex.exp_sum]
  rw [GP.Smoothing.pi_integral _ (fun i t => Complex.exp ((a i : ℂ) * (t : ℂ) * I))]
  simp_rw [one_dim, ← Complex.exp_sum, ofReal_pow, ← Finset.sum_div, Finset.sum_neg_distrib]

private theorem pair_transform (w : V ι) :
    (∫ z, wave w z ∂(standard ι).prod (standard ι)) =
      Complex.exp (-(pair w w : ℂ) / 2) := by
  have h (z : V ι) : wave w z = vectorWave w.1 z.1 * vectorWave w.2 z.2 := by
    simp [wave, pair, vectorWave, add_mul, Complex.exp_add]
  simp_rw [h]
  rw [integral_prod_mul, vector_transform, vector_transform, ← Complex.exp_add]
  simp [pair, sq, add_div]
  ring_nf


private theorem wave_rotate (t : ℝ) (w z : V ι) :
    wave w (rotate t z) = wave (rotate (-t) w) z := by
  have h : pair (rotate t z) w = pair z (rotate (-t) w) := by
    unfold pair
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [rotate, Real.cos_neg, Real.sin_neg]
    ring
  simp only [wave, h]

private theorem rotate_norm (t : ℝ) (w : V ι) :
    pair (rotate t w) (rotate t w) = pair w w := by
  unfold pair
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rotate]
  linear_combination ((w.1 i)^2 + (w.2 i)^2) * Real.sin_sq_add_cos_sq t

private theorem law_ext {μ ν : Measure (V ι)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w, (∫ z, wave w z ∂μ) = ∫ z, wave w z ∂ν) : μ = ν := by
  refine ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one
    (V := V ι) (W := V ι) (P := μ) (P' := ν)
    (L := dot (ι := ι)) (separates (ι := ι)) (dot_continuous (ι := ι)) ?_
  intro w
  simp_rw [char_apply, Real.probChar_apply]
  exact h w

private theorem continuous_wave (w : V ι) : Continuous (wave w) := by
  unfold wave pair
  fun_prop

/-- At each angle the two rotated vectors are again independent standard Gaussians. -/
theorem rotate_preserves (t : ℝ) : MeasurePreserving (rotate (ι := ι) t)
    ((standard ι).prod (standard ι)) ((standard ι).prod (standard ι)) := by
  let μ := (standard ι).prod (standard ι)
  have hm := (rotate_continuous (ι := ι) t).measurable
  refine ⟨hm, ?_⟩
  haveI : IsProbabilityMeasure (μ.map (rotate t)) := isProbabilityMeasure_map hm.aemeasurable
  change μ.map (rotate t) = μ
  refine law_ext ?_
  intro w
  rw [integral_map hm.aemeasurable (continuous_wave w).aestronglyMeasurable]
  unfold μ
  simp_rw [wave_rotate, pair_transform, rotate_norm]

end GP.Pisier
