import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian smoothing from a finite frequency box

A characteristic-function estimate on the box implies a uniform bound
on the smoothed densities at every point. The Gaussian variances may
differ between coordinates. No independence between the coordinates of
either input law is required.
-/

namespace GP.Smoothing
open MeasureTheory ProbabilityTheory Complex Set
open scoped NNReal ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι]

def transform (μ : Measure (ι → ℝ)) (t : ι → ℝ) : ℂ :=
  ∫ z, Complex.exp (((∑ i, t i * z i : ℝ) : ℂ) * I) ∂μ

def frequencies (v : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (v i)⁻¹

def peak (v : ι → ℝ≥0) : ℝ := ∏ i, (Real.sqrt (2 * Real.pi * (v i : ℝ)))⁻¹

def density (μ : Measure (ι → ℝ)) (v : ι → ℝ≥0) (a : ι → ℝ) : ℝ :=
  ∫ z, ∏ i, gaussianPDFReal (z i) (v i) (a i) ∂μ

instance frequency_probability (v : ι → ℝ≥0) : IsProbabilityMeasure (frequencies v) := by
  unfold frequencies
  infer_instance

theorem peak_nonneg (v : ι → ℝ≥0) : 0 ≤ peak v := by
  unfold peak
  exact Finset.prod_nonneg (fun _ _ => by positivity)

theorem pi_integral (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (f : ι → ℝ → ℂ) :
    (∫ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫ x, f i x ∂μ i := by
  exact @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => ℝ) f
    (fun i => {volume := μ i}) (fun i => inferInstanceAs (SigmaFinite (μ i)))

private def wave (t z : ι → ℝ) := Complex.exp (((∑ i, t i * z i : ℝ) : ℂ) * I)

private theorem wave_norm (t z : ι → ℝ) : ‖wave t z‖ = 1 := norm_exp_ofReal_mul_I _

private theorem wave_cont : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => wave p.1 p.2) := by
  unfold wave
  fun_prop

private theorem inverse_one (v : ℝ≥0) (d : ℝ) :
    (∫ t : ℝ, Complex.exp ((t : ℂ) * d * I) ∂gaussianReal 0 v⁻¹) =
      (Real.exp (-(d^2) / (2 * (v : ℝ))) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := v⁻¹) d
  rw [charFun_apply_real] at h
  simp_rw [mul_comm (d : ℂ)] at h
  rw [h, ofReal_exp]
  congr 1
  push_cast
  simp only [zero_mul, mul_zero, zero_sub, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The product Gaussian factor is the Fourier transform of the
independent frequency law with reciprocal variances. -/
private theorem inverse_prod (v : ι → ℝ≥0) (d : ι → ℝ) :
    (∫ t, wave t d ∂frequencies v) =
      ((∏ i, Real.exp (-((d i)^2) / (2 * (v i : ℝ))) : ℝ) : ℂ) := by
  unfold wave frequencies
  simp_rw [ofReal_sum, ofReal_mul, Finset.sum_mul, Complex.exp_sum, ofReal_prod]
  rw [pi_integral _ (fun i t => Complex.exp ((t : ℂ) * d i * I))]
  exact Finset.prod_congr rfl fun i _ => inverse_one _ _

private theorem wave_translate (t z a : ι → ℝ) :
    wave t (z-a) = wave t (-a) * wave t z := by
  unfold wave
  simp only [Pi.sub_apply, Pi.neg_apply, mul_sub, mul_neg, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ofReal_sub, ofReal_neg]
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem pointwise (v : ι → ℝ≥0) (z a : ι → ℝ) :
    ((∏ i, gaussianPDFReal (z i) (v i) (a i) : ℝ) : ℂ) =
      (peak v : ℂ) * ∫ t, wave t (z-a) ∂frequencies v := by
  rw [inverse_prod, ← ofReal_mul]
  unfold peak
  rw [← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [gaussianPDFReal, Pi.sub_apply]
  rw [← neg_sub (a i) (z i), neg_sq]

variable (μ ν : Measure (ι → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem transform_norm (t : ι → ℝ) : ‖transform μ t‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := wave t)
    (ae_of_all _ fun z => (wave_norm t z).le)
  simpa only [measureReal_univ_eq_one, mul_one] using h

private theorem joint_integrable (v : ι → ℝ≥0) (a : ι → ℝ) :
    Integrable (Function.uncurry (fun z t => wave t (z-a))) (μ.prod (frequencies v)) := by
  have hc : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => wave p.2 (p.1-a)) := by
    unfold wave
    fun_prop
  exact (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun z => (wave_norm _ _).le)

/-- Integrate first over the original law. The translation factor has
unit modulus and is the only dependence on the evaluation point. -/
theorem density_transform (v : ι → ℝ≥0) (a : ι → ℝ) :
    (density μ v a : ℂ) = (peak v : ℂ) *
      ∫ t, Complex.exp (((∑ i, t i * (-a i) : ℝ) : ℂ) * I) * transform μ t
        ∂frequencies v := by
  unfold density
  rw [← integral_complex_ofReal]
  simp_rw [pointwise]
  rw [integral_const_mul, integral_integral_swap (joint_integrable μ v a)]
  simp_rw [wave_translate, integral_const_mul]
  rfl

private theorem integrable_transform (v : ι → ℝ≥0) (a : ι → ℝ) :
    Integrable (fun t => wave t (-a) * transform μ t) (frequencies v) := by
  have h := (joint_integrable μ v a).integral_prod_right
  simp only [Function.uncurry_apply_pair, wave_translate, integral_const_mul] at h
  exact h

private theorem frequency_comparison (v : ι → ℝ≥0) (a : ι → ℝ)
    {bad : Set (ι → ℝ)} (hm : MeasurableSet bad)
    {ε : ℝ} (he : 0 ≤ ε)
    (ht : ∀ t, t ∉ bad → ‖transform μ t - transform ν t‖ ≤ ε) :
    ‖(∫ t, wave t (-a) * transform μ t ∂frequencies v) -
     (∫ t, wave t (-a) * transform ν t ∂frequencies v)‖ ≤
      ε + 2 * (frequencies v).real bad := by
  rw [← integral_sub (integrable_transform μ v a) (integrable_transform ν v a)]
  have hb := (integrable_const (μ := frequencies v) (2 : ℝ)).indicator hm
  have h := (integrable_const (μ := frequencies v) ε).add hb
  refine (norm_integral_le_of_norm_le h (ae_of_all _ ?_)).trans_eq ?_
  · intro t
    rw [← mul_sub, norm_mul, wave_norm, one_mul, Pi.add_apply]
    by_cases hx : t ∈ bad
    · rw [indicator_of_mem hx]
      exact (norm_sub_le _ _).trans (by linarith [transform_norm μ t, transform_norm ν t])
    · rw [indicator_of_not_mem hx, add_zero]
      exact ht t hx
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hb, integral_const, integral_indicator_const _ hm,
      measureReal_univ_eq_one, one_smul, smul_eq_mul, mul_comm]

/-- Gaussian inversion on a good set of frequencies. The estimate is
uniform in the point a. The loss off the good set is at most twice
its probability under the normalized frequency law. -/
theorem density_bound (v : ι → ℝ≥0) (a : ι → ℝ)
    {bad : Set (ι → ℝ)} (hm : MeasurableSet bad)
    {ε : ℝ} (he : 0 ≤ ε)
    (ht : ∀ t, t ∉ bad → ‖transform μ t - transform ν t‖ ≤ ε) :
    |density μ v a - density ν v a| ≤
      peak v * (ε + 2 * (frequencies v).real bad) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_sub, density_transform, density_transform,
    ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (peak_nonneg v)]
  exact mul_le_mul_of_nonneg_left (frequency_comparison μ ν v a hm he ht) (peak_nonneg v)

def outside (R : ℝ) : Set (ι → ℝ) := ⋃ i, {t | R < |t i|}

theorem outside_measurable (R : ℝ) : MeasurableSet (outside (ι := ι) R) :=
  MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const (measurable_pi_apply i).abs)

theorem marginal (v : ι → ℝ≥0) (i : ι) (S : Set ℝ) :
    (frequencies v).real {t | t i ∈ S} = (gaussianReal 0 (v i)⁻¹).real S := by
  classical
  let A : ι → Set ℝ := fun j => if j = i then S else Set.univ
  have heq : {t : ι → ℝ | t i ∈ S} = Set.univ.pi A := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro ht j
      by_cases hj : j = i
      · simpa [A, hj] using ht
      · simp [A, hj]
    · intro ht
      simpa [A] using ht i
  rw [measureReal_def, measureReal_def, heq, frequencies, Measure.pi_pi]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [A]
  · intro j _ hj
    simp [A, hj]
  · simp

/-- Two-sided Chernoff estimate for one frequency. -/
theorem frequency_tail (w : ℝ≥0) (hw : 0 < w) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 w⁻¹).real {t : ℝ | R < |t|} ≤
      2 * Real.exp (-(w : ℝ) * R^2 / 2) := by
  have hw' : 0 < (w : ℝ) := NNReal.coe_pos.mpr hw
  let g := gaussianReal 0 w⁻¹
  have he (s : ℝ) : mgf id g s = Real.exp ((w : ℝ)⁻¹ * s^2 / 2) := by
    simpa only [g, zero_mul, zero_add, NNReal.coe_inv] using
      (mgf_gaussianReal (μ := 0) (v := w⁻¹) (p := g) (X := id) Measure.map_id s)
  have hi (s : ℝ) : Integrable (fun x => Real.exp (s * id x)) g := by
    by_contra hn
    have h0 : mgf id g s = 0 := integral_undef hn
    rw [he] at h0
    exact (Real.exp_pos _).ne' h0
  have hpos : 0 ≤ (w : ℝ) * R := mul_nonneg hw'.le hR
  have h₁ := measure_ge_le_exp_mul_mgf R hpos (hi _)
  have h₂ := measure_le_le_exp_mul_mgf (-R) (neg_nonpos.mpr hpos) (hi _)
  rw [he, ← Real.exp_add] at h₁ h₂
  have hsub : {t : ℝ | R < |t|} ⊆ {t | R ≤ id t} ∪ {t | id t ≤ -R} := by
    intro t ht
    simp only [Set.mem_setOf_eq, Set.mem_union, id_eq] at *
    rcases lt_abs.mp ht with h | h
    · exact Or.inl h.le
    · exact Or.inr (by linarith)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq ?_))
  have heq : -((w:ℝ) * R) * R + (w : ℝ)⁻¹ * ((w:ℝ) * R)^2 / 2 =
      -(w : ℝ) * R^2 / 2 := by
    field_simp
    ring
  rw [neg_mul] at heq
  rw [neg_neg, neg_sq, mul_neg, neg_mul ((w:ℝ)*R) R, heq, two_mul]

theorem box_tail (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) {R : ℝ} (hR : 0 ≤ R) :
    (frequencies v).real (outside R) ≤
      ∑ i, 2 * Real.exp (-(v i : ℝ) * R^2 / 2) := by
  apply (measureReal_iUnion_fintype_le _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (marginal v i {x | R < |x|}).trans_le (frequency_tail _ (hv i) hR)

/-- Pointwise density error in any finite dimension, for unequal
positive variances and an arbitrary center a. -/
theorem box_density_bound (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    {R ε : ℝ} (hR : 0 ≤ R) (he : 0 ≤ ε)
    (ht : ∀ t : ι → ℝ, (∀ i, |t i| ≤ R) → ‖transform μ t - transform ν t‖ ≤ ε)
    (a : ι → ℝ) :
    |density μ v a - density ν v a| ≤
      peak v * (ε + 2 * ∑ i, 2 * Real.exp (-(v i : ℝ) * R^2 / 2)) := by
  have h (t : ι → ℝ) (hb : t ∉ outside R) : ∀ i, |t i| ≤ R :=
    fun i => le_of_not_gt fun hi => hb (mem_iUnion_of_mem i hi)
  refine (density_bound μ ν v a (outside_measurable R) he (fun t hb => ht t (h t hb))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (box_tail v hv hR) (by norm_num))) (peak_nonneg v)


/-- Equal variances recover the dimension-times-Gaussian-tail expression. -/
theorem common_variance_bound (w : ℝ≥0) (hw : 0 < w)
    {R ε : ℝ} (hR : 0 ≤ R) (he : 0 ≤ ε)
    (ht : ∀ t : ι → ℝ, (∀ i, |t i| ≤ R) → ‖transform μ t - transform ν t‖ ≤ ε)
    (a : ι → ℝ) :
    |density μ (fun _ => w) a - density ν (fun _ => w) a| ≤
      ((Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹)^Fintype.card ι *
        (ε + 4 * Fintype.card ι * Real.exp (-(w : ℝ) * R^2 / 2)) := by
  refine (box_density_bound μ ν (fun _ => w) (fun _ => hw) hR he ht a).trans_eq ?_
  simp only [peak, Finset.prod_const, Finset.card_univ, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Expectation under the original law of a product of translated
Gaussian functions, with a joint peak of one. -/
def bumps (η : Measure (ι → ℝ)) (v : ι → ℝ≥0) (a : ι → ℝ) : ℝ :=
  ∫ z, ∏ i, Real.exp (-((a i - z i)^2) / (2 * (v i : ℝ))) ∂η

omit [IsProbabilityMeasure μ] in
theorem density_eq_peak (v : ι → ℝ≥0) (a : ι → ℝ) :
    density μ v a = peak v * bumps μ v a := by
  simp only [density, gaussianPDFReal, Finset.prod_mul_distrib, integral_const_mul,
    peak, bumps]

/-- A Gaussian test does not require any extra smoothing of the laws.
Its finite error bound scales linearly with its joint peak A. -/
theorem product_test_bound (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    {R ε A : ℝ} (hR : 0 ≤ R) (he : 0 ≤ ε) (hA : 0 ≤ A)
    (ht : ∀ t : ι → ℝ, (∀ i, |t i| ≤ R) → ‖transform μ t - transform ν t‖ ≤ ε)
    (a : ι → ℝ) :
    |A * bumps μ v a - A * bumps ν v a| ≤
      A * (ε + 2 * ∑ i, 2 * Real.exp (-(v i : ℝ) * R^2 / 2)) := by
  have hh := box_density_bound μ ν v hv hR he ht a
  have hp : 0 < peak v := by
    unfold peak
    refine Finset.prod_pos ?_
    intro i _
    have h := NNReal.coe_pos.mpr (hv i)
    positivity
  rw [density_eq_peak, density_eq_peak, ← mul_sub, abs_mul, abs_of_pos hp] at hh
  rw [← mul_sub, abs_mul, abs_of_nonneg hA]
  exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hh hp) hA

end
end GP.Smoothing
