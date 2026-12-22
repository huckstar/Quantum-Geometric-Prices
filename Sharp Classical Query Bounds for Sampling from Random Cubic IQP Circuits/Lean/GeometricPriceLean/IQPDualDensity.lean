import GeometricPriceLean.IQPDualSmooth

/-!
# Convex mixtures and the positive part of the signed density

The law and its mixing measure are combined by the same convex weights.
The one-sided discrepancy on each measurable event is bounded by the
integral of the positive part. Passing to the complementary event gives
the other direction without an approximation or regularity assumption.
-/
noncomputable section
namespace GP.DualTest
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

private def combine (t : ℝ) (Q R : Measure ℝ) :=
  ENNReal.ofReal (1-t) • Q + ENNReal.ofReal t • R

private theorem combine_prob {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (Q R : Measure ℝ) [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    IsProbabilityMeasure (combine t Q R) := by
  constructor
  rw [combine,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    measure_univ,measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht,sub_add_cancel,ENNReal.ofReal_one]

private theorem combine_mass {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (Q R : Measure ℝ) [IsProbabilityMeasure Q] [IsProbabilityMeasure R] (s : Set ℝ) :
    (combine t Q R).real s = (1-t)*Q.real s + t*R.real s := by
  rw [combine,Measure.real,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
  rfl

private theorem combine_integral {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (Q R : Measure ℝ) {f : ℝ → ℝ} (hq : Integrable f Q) (hr : Integrable f R) :
    (∫ x, f x ∂combine t Q R) = (1-t)*(∫ x, f x ∂Q) + t*(∫ x, f x ∂R) := by
  rw [combine,integral_add_measure (hq.smul_measure ENNReal.ofReal_ne_top)
    (hr.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
    smul_eq_mul,smul_eq_mul]

theorem good_combine {f g : ℝ → ℝ} (hf : Good f) (hg : Good g)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Good (fun x => (1-t)*f x + t*g x) := by
  obtain ⟨hf0,hfi,hfo,⟨L,hL,hl⟩,hf10⟩ := hf
  obtain ⟨hg0,hgi,hgo,⟨K,hK,hk⟩,hg10⟩ := hg
  have hs := sub_nonneg.mpr ht1
  refine ⟨fun x => add_nonneg (mul_nonneg hs (hf0 x)) (mul_nonneg ht (hg0 x)),
    (hfi.const_mul _).add (hgi.const_mul _),?_,⟨L+K,add_pos hL hK,?_⟩,?_⟩
  · rw [integral_add (hfi.const_mul _) (hgi.const_mul _), integral_const_mul,
      integral_const_mul,hfo,hgo]
    ring
  · intro x y
    rw [show (1-t)*f x + t*g x - ((1-t)*f y + t*g y) =
      (1-t)*(f x-f y) + t*(g x-g y) by ring, add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg ht]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hl x y))
      ((mul_le_of_le_one_left (abs_nonneg _) ht1).trans (hk x y))
  · intro x
    exact (add_le_add (mul_le_mul_of_nonneg_left (hf10 x) hs)
      (mul_le_mul_of_nonneg_left (hg10 x) ht)).trans_eq (by ring)

theorem class_combine {f g : ℝ → ℝ} (hf : Class f) (hg : Class g)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Class (fun x => (1-t)*f x + t*g x) := by
  obtain ⟨hf,Q,ν,_,_,hq,hfQ⟩ := hf
  obtain ⟨hg,R,ξ,_,_,hr,hgR⟩ := hg
  refine ⟨good_combine hf hg ht ht1,combine t Q R,combine t ν ξ,
    combine_prob ht ht1 _ _,combine_prob ht ht1 _ _,?_,?_⟩
  · intro a b hab
    rw [combine_mass ht ht1, hq a b hab, hr a b hab,
      combine_integral ht ht1 _ _ (Variation.seg_integrable ν a b)
        (Variation.seg_integrable ξ a b)]
    ring
  · intro s hs
    rw [combine_mass ht ht1, hfQ s hs, hgR s hs,
      integral_add (hf.2.1.integrableOn.const_mul _) (hg.2.1.integrableOn.const_mul _),
      integral_const_mul,integral_const_mul]

theorem target_event (s : Set ℝ) (hs : MeasurableSet s) :
    Target.law.real s = ∫ x in s, p x := by
  have hc : Continuous p := by unfold p Target.weight; fun_prop
  erw [Measure.real,Target.law,withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ Target.density_nonneg)
      hc.aestronglyMeasurable]

theorem positive_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => max (f x - g x) 0) := by
  have hi := hf.sub hg
  refine hi.norm.mono' (hi.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

private theorem delta_of_integrable (hp : Integrable p) {f : ℝ → ℝ} (hf : Class f) :
    Variation.deltaQuarter Target.law ≤ ∫ x, max (p x - f x) 0 := by
  obtain ⟨hf,Q,ν,hQ,hν,hq,hfQ⟩ := hf
  have hb : BddBelow (Variation.admissible Target.law) := by
    refine ⟨0,?_⟩
    rintro _ ⟨R,σ,_,_,_,rfl⟩
    simpa only [measureReal_empty,sub_zero] using
      Variation.event_le_tv Target.law R MeasurableSet.empty
  have hv (s : Set ℝ) (hs : MeasurableSet s) :
      Target.law.real s - Q.real s ≤ ∫ x, max (p x - f x) 0 := by
    have hi := positive_integrable hp hf.2.1
    rw [target_event s hs,hfQ s hs,← integral_sub hp.integrableOn hf.2.1.integrableOn]
    refine le_trans ?_ (setIntegral_le_integral (s := s) hi
      (ae_of_all _ (fun x => le_max_right _ _)))
    exact setIntegral_mono (hp.sub hf.2.1).integrableOn hi.integrableOn
      (fun _ => le_max_left _ _)
  refine le_trans (csInf_le hb (show Variation.tv Target.law Q ∈
    Variation.admissible Target.law from ⟨Q,ν,hQ,hν,hq,rfl⟩)) ?_
  apply csSup_le
  · exact ⟨_,∅,MeasurableSet.empty,rfl⟩
  rintro _ ⟨s,hs,rfl⟩
  refine abs_sub_le_iff.mpr ⟨hv s hs,?_⟩
  have h := hv sᶜ hs.compl
  rw [measureReal_compl hs,measureReal_compl hs,measureReal_univ_eq_one,
    measureReal_univ_eq_one] at h
  linarith only [h]


theorem q_class (c : ℝ) : Class (q c) := by
  refine ⟨good_q c,gaussianReal c (1/4),Measure.dirac c,inferInstance,inferInstance,
    Variation.dirac_mixture c,?_⟩
  intro s _
  rw [Measure.real,gaussianReal_apply_eq_integral _ (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rfl

theorem mix_class {f : ℝ → ℝ} (hf : Class f) (c : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) : Class (fun x => (1-t)*f x + t*q c x) :=
  class_combine hf (q_class c) ht ht1

theorem delta_bound {f : ℝ → ℝ} (hf : Class f) :
    Variation.deltaQuarter Target.law ≤ ∫ x, max (p x - f x) 0 :=
  delta_of_integrable good_p.2.1 hf

end GP.DualTest
