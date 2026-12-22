import GeometricPriceLean.IQPPlateauMixShift
import Mathlib.MeasureTheory.Integral.Prod

/-!
# An interval specification determines the mixture on every measurable event

The comparison law is the pushforward of the shift distribution and an
independent centered Gaussian under addition. Its values on bounded
half-open intervals characterize it as a probability measure.
-/

noncomputable section
namespace GP.Plateau
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

private def sumLaw (ν : Measure ℝ) :=
  (ν.prod (gaussianReal 0 (1/4))).map (fun z => z.1 + z.2)

private theorem sumLaw_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sumLaw ν) := by
  constructor
  rw [sumLaw,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]

private theorem sumLaw_mass (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {S : Set ℝ} (hs : MeasurableSet S) :
    (sumLaw ν).real S = ∫ c, shifted S c ∂ν := by
  let μ := gaussianReal 0 (1/4)
  let W := fun z : ℝ × ℝ => z.1 + z.2
  have hw : Measurable W := by unfold W; fun_prop
  have hm : Measurable (S.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hs
  have hI : Integrable (fun z => S.indicator (1 : ℝ → ℝ) (W z)) (ν.prod μ) := by
    simp_rw [← Set.indicator_comp_right]
    exact (integrable_const (1:ℝ)).indicator (hw hs)
  change ((ν.prod μ).map W).real S = _
  rw [← integral_indicator_one hs,integral_map hw.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ hI]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  have he : μ.map (fun x => c + x) = gaussianReal c (1/4) := by
    unfold μ
    rw [gaussianReal_map_const_add,zero_add]
  rw [shifted,← he,← integral_indicator_one hs,
    integral_map (by fun_prop) hm.aestronglyMeasurable]

theorem mixture_event {Q ν : Measure ℝ} [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hm : Variation.IsMixture Q ν) {S : Set ℝ} (hs : MeasurableSet S) :
    Q.real S = ∫ c, shifted S c ∂ν := by
  haveI := sumLaw_prob ν
  have he : Q = sumLaw ν := by
    apply Measure.ext_of_Ioc
    intro a b hab
    apply (ENNReal.toReal_eq_toReal (measure_ne_top Q _) (measure_ne_top (sumLaw ν) _)).mp
    change Q.real (Ioc a b) = (sumLaw ν).real (Ioc a b)
    rw [hm a b hab.le,sumLaw_mass ν measurableSet_Ioc]
    simp_rw [shifted, Variation.gaussian_quarter_interval _ a b hab.le, integral_div]
  rw [he,sumLaw_mass ν hs]

theorem target_sq {S : Set ℝ} (hs : MeasurableSet S) :
    Target.law.real S = ∫ z in S, z^2 ∂gaussianReal 0 1 := by
  have h := GP.DualTest.p_eq (S.indicator 1)
  have hmul (f : ℝ → ℝ) (x : ℝ) : S.indicator 1 x * f x = S.indicator f x := by
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [hmul GP.DualTest.p, hmul (fun z => z^2)] at h
  rw [GP.DualTest.target_event S hs,← integral_indicator hs,
      ← integral_indicator hs]
  exact h

end GP.Plateau
