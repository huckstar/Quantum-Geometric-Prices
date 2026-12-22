import GeometricPriceLean.IQPBands
import Mathlib.MeasureTheory.Integral.Layercake

/-! The single-label ideal score via the layers of (1−x²)₊.
    The closed interval convention is valid even for atomic circuit laws. -/

noncomputable section
namespace GP.Ideal

open GP.Adaptive GP.Cubic GP.Paths GP.Single
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

def clip (x : ℝ) := max (1-x^2) 0

theorem clip_range (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith only [sq_nonneg x]) zero_le_one⟩

theorem clip_int (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable clip μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' (show Continuous clip by
    unfold clip
    fun_prop).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (clip_range x).1]
    exact (clip_range x).2

def layer (μ : Measure ℝ) (t : ℝ) := μ.real {x | t ≤ clip x}

theorem clip_integral (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ x, clip x ∂μ = ∫ t in Ioc (0:ℝ) 1, layer μ t :=
  (clip_int μ).integral_eq_integral_Ioc_meas_le
    (ae_of_all _ fun x => (clip_range x).1) (ae_of_all _ fun x => (clip_range x).2)

theorem layer_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IntegrableOn (layer μ) (Ioc (0:ℝ) 1) := by
  have h : Antitone (layer μ) := fun _ _ ht =>
    measureReal_mono (fun _ hx => ht.trans hx)
  exact (h.antitoneOn (s := Icc 0 1)).integrableOn_isCompact isCompact_Icc |>.mono_set Ioc_subset_Icc_self

theorem layer_eq (μ : Measure ℝ) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    layer μ t = μ.real {x | |x| ≤ Real.sqrt (1-t)} := by
  unfold layer
  congr 1
  ext x
  simp only [mem_setOf_eq, clip, le_max_iff, not_le.mpr ht.1, or_false,
    Real.le_sqrt (abs_nonneg x) (sub_nonneg.mpr ht.2), sq_abs]
  constructor <;> intro hx <;> linarith

theorem clip_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (h : ∀ r, |μ.real {x | |x| ≤ r} - ν.real {x | |x| ≤ r}| ≤ ε) :
    (∫ x, clip x ∂ν) ≤ (∫ x, clip x ∂μ) + ε := by
  rw [clip_integral, clip_integral]
  have hi : IntegrableOn (fun _ => ε) (Ioc (0:ℝ) 1) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have hb : ∀ t ∈ Ioc (0:ℝ) 1, layer ν t ≤ layer μ t + ε := by
    intro t ht
    rw [layer_eq ν t ht, layer_eq μ t ht]
    linarith only [(abs_le.mp (h (Real.sqrt (1-t)))).1]
  have he := setIntegral_mono_on (layer_integrable ν) ((layer_integrable μ).add hi)
    measurableSet_Ioc hb
  simp only [Pi.add_apply] at he
  rw [integral_add (layer_integrable μ) hi, setIntegral_const] at he
  simpa using he

private theorem density_derivative (x : ℝ) : HasDerivAt
    (fun t => t * gaussianPDFReal 0 1 t) (gaussianPDFReal 0 1 x * (1-x^2)) x := by
  have hd := (hasDerivAt_id' x).mul ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  convert hd using 1
  norm_num
  ring

/-- Exact Gaussian clipping deficit at the unit cutoff. -/
theorem gaussian_clip : (∫ x, clip x ∂gaussianReal 0 1) = 2 * gaussianPDFReal 0 1 1 := by
  let f := fun x => gaussianPDFReal 0 1 x * (1-x^2)
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  have he : (fun x => gaussianPDFReal 0 1 x * clip x) = (Icc (-1:ℝ) 1).indicator f := by
    funext x
    by_cases h : x ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem h, clip, max_eq_left (sub_nonneg.mpr
        ((sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr h)))]
    · have h' := lt_of_not_ge (fun hsq : x^2 ≤ 1 => h (abs_le.mp ((sq_le_one_iff_abs_le_one x).mp hsq)))
      rw [indicator_of_not_mem h, clip, max_eq_right (sub_nonpos.mpr h'.le), mul_zero]
  have hn : gaussianPDFReal 0 1 (-1) = gaussianPDFReal 0 1 1 := by
    simp [gaussianPDFReal]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => density_derivative x)
      (hc.intervalIntegrable _ _), hn]
  ring

variable {m : ℕ} (p : Site m → Bit) (y : Site m)

def first (μ : Measure (Fin 2 → ℝ)) := μ.map (fun z => z 0)

instance (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (first μ) :=
  isProbabilityMeasure_map (measurable_pi_apply 0).aemeasurable

theorem first_probability (μ : Measure (Fin 2 → ℝ)) (r : ℝ) :
    (first μ).real {x | |x| ≤ r} = μ.real (Bands.strip {0} r) := by
  rw [measureReal_def, first, Measure.map_apply (measurable_pi_apply 0)
    (show MeasurableSet {x : ℝ | |x| ≤ r} from measurableSet_le measurable_id.abs measurable_const), measureReal_def]
  congr 2
  ext z
  simp [Bands.strip]

theorem first_clip : (∫ z, clip z ∂first (Pair.law p 0 y)) =
    𝔼 X, clip (amp p X y) := by
  have hc : Continuous clip := by unfold clip; fun_prop
  rw [first, integral_map (measurable_pi_apply 0).aemeasurable hc.aestronglyMeasurable,
    Pair.law, integral_map (measurable_of_countable _).aemeasurable
      (show Continuous (fun x : Fin 2 → ℝ => clip (x 0)) by fun_prop).aestronglyMeasurable, PhaseLaw.uniform,
    integral_smul_measure, integral_count, Fintype.expect_eq_sum_div_card]
  simp [Pair.values, div_eq_mul_inv,mul_comm]

theorem clipped_expectation :
    (𝔼 X, Fixed.hit (Single.law p) X y * (amp p X y)^2) =
    (first (Pair.law p 0 y)).real {x | |x| ≤ 1} - ∫ z, clip z ∂first (Pair.law p 0 y) := by
  rw [first_probability, first_clip]
  change _ = (Pair.law p 0 y).real (Pair.band {0}) - _
  rw [Pair.marginal, ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro X _
  rw [Pair.hit,clip]
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr h))]
    ring
  · rename_i h
    have he := lt_of_not_ge (mt (sq_le_one_iff_abs_le_one _).mp h)
    rw [max_eq_right (sub_nonpos.mpr he.le),zero_mul,sub_zero]

theorem original_eq : Fixed.original (Single.law p) =
    𝔼 y, 𝔼 X, Fixed.hit (Single.law p) X y * (amp p X y)^2 := by
  rw [Fixed.original, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro X _
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Single.law, mul_div_assoc]

/-- Uniform strip estimates imply the ideal-score hypothesis of the fixed-kernel test.
    Only the unshifted first marginal is needed. -/
theorem original_bound {ε : ℝ}
    (h : ∀ y r, |(Pair.law p 0 y).real (Bands.strip {0} r) -
       (Reference.law (Pair.weights p 0 y)).real (Bands.strip {0} r)| ≤ ε) :
    Fixed.original (Single.law p) ≤
      (gaussianReal 0 1).real {x : ℝ | |x| ≤ 1} - 2 * gaussianPDFReal 0 1 1 + 2 * ε := by
  rw [original_eq]
  refine Finset.expect_le Finset.univ_nonempty ?_
  intro z _
  let μ := first (Pair.law p 0 z)
  have hi (r : ℝ) : |μ.real {x | |x| ≤ r} - (gaussianReal 0 1).real {x | |x| ≤ r}| ≤ ε := by
    have he : first (Reference.law (Pair.weights p 0 z)) = gaussianReal 0 1 :=
      Reference.marginal _ 0 (Pair.weights_norm p 0 z 0)
    rw [← he, first_probability, first_probability]
    exact h z r
  have hb := clip_bound μ (gaussianReal 0 1) hi
  rw [gaussian_clip] at hb
  rw [clipped_expectation]
  linarith only [hb, (abs_le.mp (hi 1)).2]


/-- Explicit bound sharing the error term of the translated pair estimate. -/
theorem estimate (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) :
    Fixed.original (Single.law p) ≤
      (gaussianReal 0 1).real {x : ℝ | |x| ≤ 1} - 2 * gaussianPDFReal 0 1 1 +
      (6 * Real.exp (-(u^6)) + 24 * Real.exp (-u/2) + 24 / Real.sqrt u) := by
  have hd : (Fintype.card (Fin 2) : ℝ) ≤ u := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  refine (original_bound p (ε := 2 * Real.exp (-(u^6)) + 8 * Real.exp (-u/2) +
    8 / Real.sqrt u) ?_).trans ?_
  · intro z r
    rw [Pair.law_eq]
    have ht := Comparison.smoothed u hu hm hd (Pair.weights p 0 z)
      (Pair.weights_norm p 0 z) (Pair.weights_bound p 0 z u)
    unfold Comparison.smoothTV at ht
    refine (Bands.band_bound _ _ (fun i =>
      Reference.marginal _ i (Pair.weights_norm p 0 z i)) u hu {0} r).trans ?_
    norm_num only [Fintype.card_fin, Nat.cast_ofNat]
    linarith only [ht]
  · apply add_le_add_left
    rw [show (24:ℝ) / Real.sqrt u = 3 * (8 / Real.sqrt u) by ring]
    linarith only [Real.exp_pos (-(u^6)), Real.exp_pos (-u/2),
      show 0 ≤ 8 / Real.sqrt u by positivity]

end GP.Ideal
