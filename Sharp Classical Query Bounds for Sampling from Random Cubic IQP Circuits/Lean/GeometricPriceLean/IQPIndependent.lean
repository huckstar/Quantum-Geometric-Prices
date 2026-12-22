import GeometricPriceLean.IQPPair

/-!
# Independent Gaussian reference for the two-score band test

The product measure has no covariance term. In particular, the centered
two-row statistic vanishes exactly at its one-dimensional band probability.
-/

noncomputable section
namespace GP.Independent
open MeasureTheory ProbabilityTheory Complex Set
open scoped NNReal ENNReal

/-- Two independent standard real Gaussians. -/
def law : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)

instance law_probability : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- The standard Gaussian mass of the centered unit band. -/
def p : ℝ := (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1)

/-- Every interval of positive length has positive standard normal mass. -/
theorem interval_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1).real (Set.Icc a b) := by
  rw [measureReal_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have he := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hz
  rw [Real.volume_Icc] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' he

theorem p_pos : 0 < p := interval_pos (by norm_num)

theorem p_lt_one : p < 1 := by
  have hs : Set.Icc (2:ℝ) 3 ⊆ (Set.Icc (-1:ℝ) 1)ᶜ := by
    intro x hx h
    exact (not_lt_of_ge hx.1) (lt_of_le_of_lt h.2 (by norm_num))
  have hm := (interval_pos (by norm_num : (2:ℝ) < 3)).trans_le (measureReal_mono hs)
  rw [measureReal_compl measurableSet_Icc, measureReal_univ_eq_one] at hm
  exact sub_pos.mp hm

theorem p_mem : p ∈ Set.Ioo (0:ℝ) 1 := ⟨p_pos, p_lt_one⟩

theorem marginal_real (i : Fin 2) (S : Set ℝ) :
    law.real {z | z i ∈ S} = (gaussianReal 0 1).real S := by
  simpa only [GP.Smoothing.frequencies, inv_one, law] using
    GP.Smoothing.marginal (fun _ : Fin 2 => (1 : ℝ≥0)) i S

theorem marginal (i : Fin 2) :
    law.map (fun z => z i) = gaussianReal 0 1 := by
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  have h := marginal_real i S
  rw [measureReal_def, measureReal_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem marginal_band (i : Fin 2) : law.real (GP.Pair.band {i}) = p := by
  have he : GP.Pair.band {i} = {z : Fin 2 → ℝ | z i ∈ Set.Icc (-1:ℝ) 1} := by
    ext z
    simp [GP.Pair.band, abs_le]
  rw [he, marginal_real]
  rfl

theorem joint_band : law.real (GP.Pair.band Finset.univ) = p ^ 2 := by
  have he : GP.Pair.band Finset.univ =
      Set.univ.pi (fun _ : Fin 2 => Set.Icc (-1:ℝ) 1) := by
    ext z
    simp only [GP.Pair.band, Set.mem_setOf_eq, Finset.mem_univ, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, abs_le, forall_true_left]
  rw [he, measureReal_def, law, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul, sq]
  rfl

theorem centered : GP.Pair.centered law p = 0 := by
  rw [GP.Pair.centered, joint_band, marginal_band]
  ring

private theorem one_dim (a : ℝ) :
    (∫ t : ℝ, Complex.exp ((a : ℂ) * (t : ℂ) * I) ∂gaussianReal 0 1) =
      Complex.exp (-((a : ℂ) ^ 2) / 2) := by
  rw [← charFun_apply_real, charFun_gaussianReal]
  simp [neg_div]

/-- The independent law has the sum of the two coordinate variances. -/
theorem transform (ω : Fin 2 → ℝ) :
    GP.Smoothing.transform law ω = GP.Characteristic.normalCF (ω 0 ^ 2 + ω 1 ^ 2) := by
  unfold GP.Smoothing.transform law GP.Characteristic.normalCF
  simp_rw [ofReal_sum, ofReal_mul, Finset.sum_mul, Complex.exp_sum]
  rw [GP.Smoothing.pi_integral _ (fun i t => Complex.exp ((ω i : ℂ) * (t : ℂ) * I))]
  simp_rw [one_dim, ← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    Fin.sum_univ_two, ofReal_add, ofReal_pow]

end GP.Independent
