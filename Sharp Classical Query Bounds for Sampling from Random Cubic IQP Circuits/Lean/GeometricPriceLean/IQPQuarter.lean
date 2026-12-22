import GeometricPriceLean.IQPCharacterAverage
import GeometricPriceLean.IQPNonempty
import GeometricPriceLean.IQPTarget

/-!
# Quarter-variance smoothing of tests supported on the eight intervals

The law of the smoothed scalar is a Gaussian with the chosen shift as
its mean. Its probability of the witness event is bounded at every shift,
so the same estimate holds for any measurable test below the indicator.
-/

noncomputable section
namespace GP.Quarter
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem scaled_law (c : ℝ) :
    (gaussianReal 0 1).map (fun x => c + Real.sqrt (1/4) * x) = gaussianReal c (1/4) := by
  have h : (⟨Real.sqrt (1/4) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1/4 := by
    apply NNReal.eq
    change Real.sqrt (1/4)^2 = ((1/4 : ℝ≥0) : ℝ)
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact Real.sq_sqrt (by norm_num)
  change (gaussianReal 0 1).map ((c + ·) ∘ (Real.sqrt (1/4) * ·)) = _
  rw [← Measure.map_map (measurable_id'.const_add _) (measurable_id'.const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_const_add, h, mul_zero, zero_add, mul_one]

theorem smooth_eq {g : ℝ → ℝ} (hg : Measurable g) (c : ℝ) :
    Pisier.K (1/4) g c = ∫ x, g x ∂gaussianReal c (1/4) := by
  rw [← scaled_law, integral_map (Continuous.aemeasurable (by fun_prop))
    hg.aestronglyMeasurable]
  rfl

theorem event_gap (c : ℝ) :
    0.01302 < Target.law.real Variation.event -
      (gaussianReal c (1/4)).real Variation.event := by
  rw [Variation.target_event Target.intervals,
    Variation.mixture_event (Variation.dirac_mixture c), ← sub_div]
  exact Witness.eight_interval_gap (Measure.dirac c)

theorem shift {g : ℝ → ℝ} (hg : Measurable g) (hr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (he : ∀ x, x ∉ Variation.event → g x = 0) (c : ℝ) :
    Pisier.K (1/4) g c ≤ Target.law.real Variation.event - 0.01302 := by
  have hi : Integrable g (gaussianReal c (1/4)) := by
    refine (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1]
    exact (hr x).2
  rw [smooth_eq hg]
  refine le_trans ?_ (show (gaussianReal c (1/4)).real Variation.event ≤
      Target.law.real Variation.event - 0.01302 by linarith only [event_gap c])
  rw [← integral_indicator_one Variation.event_measurable]
  apply integral_mono hi ((integrable_const (1:ℝ)).indicator Variation.event_measurable)
  intro x
  by_cases hx : x ∈ Variation.event
  · rw [Set.indicator_of_mem hx]
    exact (hr x).2
  · rw [Set.indicator_of_not_mem hx, he x hx]

end GP.Quarter
