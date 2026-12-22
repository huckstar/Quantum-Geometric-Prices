import GeometricPriceLean.IQPCubeLimit
import GeometricPriceLean.IQPCubeLaw

/-! The squared-correlation bound for the actual bivariate Gaussian law,
including singular translates. -/

noncomputable section
namespace GP.Covariance
open GP.Adaptive GP.Paths GP.Cubic GP.Fibers
open GP.Characteristic GP.Smoothing Filter MeasureTheory ProbabilityTheory

variable {m : ℕ} (p : Site m → Bit) (b : Tape m) (y : Site m)

local notation "q" => Measure.real (gaussianReal 0 1) (Set.Icc (-1) 1)

theorem reference_band :
    (Reference.law (Pair.weights p b y)).real (Pair.band {0}) = q := by
  rw [← Reference.marginal _ 0 (Pair.weights_norm p b y 0), measureReal_def,
    measureReal_def, Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc]
  congr 2
  ext z
  simp [Pair.band, abs_le]

private theorem bound_of_sign_law
    (μ : ℕ → Measure (Fin 2 → ℝ)) [∀ n, IsProbabilityMeasure (μ n)]
    (hm : ∀ n, 0 < n → (μ n).real (Bands.strip {0} 1) = avg (band n))
    (hj : ∀ n, 0 < n → (μ n).real (Bands.strip Finset.univ 1) = pair (singleBias b) (band n))
    (ht : ∀ n (t : Fin 2 → ℝ), transform (μ n) t =
      ((((1+singleBias b)/2 * Real.cos ((t 0+t 1)/Real.sqrt n) +
      (1-singleBias b)/2 * Real.cos ((t 0-t 1)/Real.sqrt n))^n : ℝ) : ℂ)) :
    Pair.centered (Reference.law (Pair.weights p b y)) q ≤ q * (1-q) * singleBias b ^ 2 := by
  let ν := Reference.law (Pair.weights p b y)
  have hn (i : Fin 2) : ν.map (fun z => z i) = gaussianReal 0 1 :=
    Reference.marginal _ _ (Pair.weights_norm p b y i)
  have hc (t : Fin 2 → ℝ) :
      Tendsto (fun n => transform (μ n) t) atTop (nhds (transform ν t)) := by
    dsimp only [ν]
    simp_rw [ht, Pair.gaussian_transform, normalCF, Pair.variance]
    have hz := (transform_limit (singleBias b) (t 0) (t 1)).ofReal
    simp only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      at hz
    exact hz
  have hm' : Tendsto (fun n => avg (band n)) atTop (nhds q) := by
    rw [← reference_band p b y]
    exact (Bands.strip_limit μ ν hn hc {0} 1).congr'
      ((eventually_gt_atTop 0).mono hm)
  have hj' : Tendsto (fun n => pair (singleBias b) (band n)) atTop
      (nhds (ν.real (Pair.band Finset.univ))) :=
    (Bands.strip_limit μ ν hn hc Finset.univ 1).congr'
      ((eventually_gt_atTop 0).mono hj)
  rw [Pair.centered, reference_band]
  have hh := limiting_band_bound (Pair.bias_abs b) hm' hj'
  dsimp only [ν] at hh
  linarith only [hh]


/-- The centered Gaussian band statistic is bounded by the variance
of one indicator times the square of the exact circuit correlation. -/
theorem gaussian_bound : Pair.centered (Reference.law (Pair.weights p b y)) q ≤
    q * (1-q) * singleBias b ^ 2 := by
  have hr := Pair.bias_abs b
  letI : ∀ n, IsProbabilityMeasure (law (singleBias b) n) := law_probability _ hr
  exact bound_of_sign_law p b y (law (singleBias b))
    (law_marginal _ hr) (law_joint _ hr) (law_transform _ hr)

end GP.Covariance
