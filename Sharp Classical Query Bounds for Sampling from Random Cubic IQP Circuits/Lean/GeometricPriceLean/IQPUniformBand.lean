import GeometricPriceLean.IQPCubeLimit
import GeometricPriceLean.IQPCubeLaw
import GeometricPriceLean.IQPIndependent
import GeometricPriceLean.IQPIdeal

/-!
# Uniform two-dimensional comparison at the unit band

A finite box of frequencies suffices to test the centered covariance,
the clipped deficit, and the score-weighted band probability. Compactness
is used only for the scalar correlation parameter. The reference measure
is valid even for the two singular endpoint correlations.
-/

noncomputable section
namespace GP.UniformBand
open Filter MeasureTheory ProbabilityTheory
open GP.Smoothing GP.Characteristic
open GP.Independent (p)

abbrev Plane := Fin 2 → ℝ

def mix (r : ℝ) (z : Plane) : Plane := ![z 0, r * z 0 + Real.sqrt (1-r^2) * z 1]

theorem mix_continuous (r : ℝ) : Continuous (mix r) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [mix] <;> fun_prop

def reference (r : ℝ) : Measure Plane := Independent.law.map (mix r)

instance reference_probability (r : ℝ) : IsProbabilityMeasure (reference r) :=
  isProbabilityMeasure_map (mix_continuous r).aemeasurable

theorem reference_transform {r : ℝ} (hr : |r| ≤ 1) (t : Plane) :
    transform (reference r) t = normalCF ((t 0)^2+(t 1)^2+2*t 0*t 1*r) := by
  let a : Plane := ![t 0+r*t 1,Real.sqrt (1-r^2)*t 1]
  have he (z : Plane) : ∑ i, t i * mix r z i = ∑ i, a i * z i := by
    simp [mix,a,Fin.sum_univ_two]
    ring
  have hc : Continuous (fun z : Plane =>
      Complex.exp (((∑ i, t i * z i : ℝ) : ℂ) * Complex.I)) := by fun_prop
  rw [transform,reference,integral_map (mix_continuous r).aemeasurable hc.aestronglyMeasurable]
  simp_rw [he]
  change transform Independent.law a = _
  rw [Independent.transform]
  congr 1
  change (t 0+r*t 1)^2+(Real.sqrt (1-r^2)*t 1)^2 = _
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one r).mpr hr))]
  ring

theorem reference_marginal {r : ℝ} (hr : |r| ≤ 1) (i : Fin 2) :
    (reference r).map (fun z => z i) = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext x
  let t := fun j : Fin 2 => if i = j then x else 0
  have hc : Continuous (fun z : ℝ => Complex.exp ((x : ℂ) * (z : ℂ) * Complex.I)) := by fun_prop
  rw [charFun_apply_real,integral_map (measurable_pi_apply i).aemeasurable
    hc.aestronglyMeasurable,charFun_gaussianReal]
  have he (z : Plane) : ∑ j, t j * z j = x * z i := by simp [t,ite_mul]
  have ht : (t 0)^2+(t 1)^2+2*t 0*t 1*r = x^2 := by fin_cases i <;> simp [t]
  have h := reference_transform hr t
  simp only [transform,he,Complex.ofReal_mul,ht,normalCF] at h
  rw [h]
  simp [neg_div]


theorem reference_band {r : ℝ} (hr : |r| ≤ 1) :
    (reference r).real (Pair.band {0}) = p := by
  rw [Independent.p, ← reference_marginal hr 0, measureReal_def,
    measureReal_def, Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc]
  congr 2
  ext z
  simp [Pair.band, abs_le]

/-- Correlation squared controls the covariance of symmetric Gaussian
band indicators for every correlation in the closed unit interval. -/
theorem reference_bound {r : ℝ} (hr : |r| ≤ 1) :
    Pair.centered (reference r) p ≤ p * (1-p) * r^2 := by
  letI : ∀ n, IsProbabilityMeasure (Covariance.law r n) := Covariance.law_probability _ hr
  have hc (t : Plane) : Tendsto (fun n => transform (Covariance.law r n) t)
      atTop (nhds (transform (reference r) t)) := by
    simp_rw [Covariance.law_transform r hr, reference_transform hr, normalCF]
    have hz := (Covariance.transform_limit r (t 0) (t 1)).ofReal
    simp only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      at hz
    exact hz
  have h := Bands.strip_limit (Covariance.law r) (reference r) (reference_marginal hr) hc
  have hm : Tendsto (fun n => Covariance.avg (Covariance.band n)) atTop (nhds p) := by
    rw [← reference_band hr]
    exact (h {0} 1).congr' ((eventually_gt_atTop 0).mono (Covariance.law_marginal r hr))
  have hj : Tendsto (fun n => Covariance.pair r (Covariance.band n)) atTop
      (nhds ((reference r).real (Pair.band Finset.univ))) :=
    (h Finset.univ 1).congr' ((eventually_gt_atTop 0).mono (Covariance.law_joint r hr))
  rw [Pair.centered, reference_band hr]
  linarith only [Covariance.limiting_band_bound hr hm hj]

section Limits
variable (μ : ℕ → Measure Plane) [∀ n, IsProbabilityMeasure (μ n)]
    {r : ℝ} (hr : |r| ≤ 1)
    (ht : ∀ t, Tendsto (fun n => transform (μ n) t) atTop
      (nhds (transform (reference r) t)))

include hr ht

theorem clip_limit : Tendsto (fun n => ∫ x, Ideal.clip x ∂Ideal.first (μ n))
    atTop (nhds (2 * gaussianPDFReal 0 1 1)) := by
  rw [← Ideal.gaussian_clip, ← show Ideal.first (reference r) = gaussianReal 0 1 from
    reference_marginal hr 0]
  simp_rw [Ideal.clip_integral]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (Ideal.layer_integrable _).aestronglyMeasurable)
    (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)) ?_ ?_
  · intro n
    apply ae_of_all
    intro t
    rw [Ideal.layer,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    simp_rw [Ideal.layer_eq _ t ht', Ideal.first_probability]
    exact Bands.strip_limit μ (reference r) (reference_marginal hr) ht {0} _

theorem band_limit : Tendsto (fun n => (μ n).real (Pair.band {0})) atTop (nhds p) := by
  rw [← reference_band hr]
  exact Bands.strip_limit μ _ (reference_marginal hr) ht {0} 1

theorem centered_limit : Tendsto (fun n => Pair.centered (μ n) p) atTop
    (nhds (Pair.centered (reference r) p)) := by
  have h := Bands.strip_limit μ (reference r) (reference_marginal hr) ht
  exact ((h Finset.univ 1).sub ((h {0} 1).const_mul (2*p))).add_const (p^2)

end Limits



def Close (A : ℝ) (μ : Measure Plane) (r : ℝ) : Prop :=
  ∀ t : Plane, |t 0| ≤ A → |t 1| ≤ A →
    ‖transform μ t - normalCF ((t 0)^2+(t 1)^2+2*t 0*t 1*r)‖ ≤ 1/A

def Targets (ε : ℝ) (μ : Measure Plane) (r : ℝ) : Prop :=
  Pair.centered μ p ≤ p*(1-p)*r^2 + ε ∧
  μ.real (Pair.band {0}) - (∫ x, Ideal.clip x ∂Ideal.first μ) ≤
    p - 2 * gaussianPDFReal 0 1 1 + ε ∧
  |(∫ x, Ideal.clip x ∂Ideal.first μ) - 2 * gaussianPDFReal 0 1 1| ≤ ε

theorem transform_limit (μ : ℕ → Measure Plane) {A s : ℕ → ℝ} (hA : Tendsto A atTop atTop)
    {r : ℝ} (hr : |r| ≤ 1) (hs : Tendsto s atTop (nhds r))
    (hc : ∀ n, Close (A n) (μ n) (s n)) (t : Plane) :
    Tendsto (fun n => transform (μ n) t) atTop (nhds (transform (reference r) t)) := by
  let f := fun a : ℝ => normalCF ((t 0)^2+(t 1)^2+2*t 0*t 1*a)
  have hf : Continuous f := by unfold f normalCF; fun_prop
  have h₁ : Tendsto (fun n => ‖transform (μ n) t - f (s n)‖) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hA)
    filter_upwards [hA.eventually (eventually_ge_atTop |t 0|),
      hA.eventually (eventually_ge_atTop |t 1|)] with n hn hm
    exact hc n t hn hm
  have h₂ := (tendsto_zero_iff_norm_tendsto_zero.mpr h₁).add ((hf.tendsto r).comp hs)
  rw [reference_transform hr]
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using h₂

theorem eventually_targets (μ : ℕ → Measure Plane) [∀ n, IsProbabilityMeasure (μ n)]
    {A s : ℕ → ℝ} (hA : Tendsto A atTop atTop) {r : ℝ} (hr : |r| ≤ 1)
    (hs : Tendsto s atTop (nhds r)) (hc : ∀ n, Close (A n) (μ n) (s n))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, Targets ε (μ n) (s n) := by
  have ht := transform_limit μ hA hr hs hc
  have h₁ := (centered_limit μ hr ht).sub ((hs.pow 2).const_mul (p*(1-p)))
  have h₂ := (band_limit μ hr ht).sub (clip_limit μ hr ht)
  have h₃ := ((clip_limit μ hr ht).sub_const (2*gaussianPDFReal 0 1 1)).abs
  rw [sub_self, abs_zero] at h₃
  have hε : Pair.centered (reference r) p - p*(1-p)*r^2 < ε :=
    (sub_nonpos.mpr (reference_bound hr)).trans_lt he
  filter_upwards [h₁.eventually (gt_mem_nhds hε),
    h₂.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)),
    h₃.eventually (gt_mem_nhds he)] with n ha hb hd
  exact ⟨by linarith only [ha], hb.le, hd.le⟩


private theorem compactness (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : Measure Plane) [IsProbabilityMeasure μ] (r : ℝ),
      |r| ≤ 1 → Close A μ r → Targets ε μ r := by
  by_contra h
  have bad (n : ℕ) : ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧
      ∃ r : ℝ, |r| ≤ 1 ∧ Close (n+1) μ r ∧ ¬ Targets ε μ r := by
    by_contra! hn
    exact h ⟨n+1, by positivity, fun μ hμ r hr hc => hn μ hμ r hr hc⟩
  choose μ hμ s hs hc hb using bad
  obtain ⟨r,hr,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, s n ∈ Set.Icc (-1:ℝ) 1 from fun n => abs_le.mp (hs n))
  have hA : Tendsto (fun n => (φ n : ℝ)+1) atTop atTop := by
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  letI : ∀ n, IsProbabilityMeasure ((μ ∘ φ) n) := fun n => hμ (φ n)
  obtain ⟨n,hn⟩ := (eventually_targets (μ ∘ φ) hA (abs_le.mpr hr) hlim
    (fun n => hc (φ n)) he).exists
  exact hb (φ n) hn

/-- Uniformly in the correlation, including ±1, closeness on a finite
frequency box suffices for all three test inequalities. -/
theorem uniform_all (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] (r : ℝ),
    |r| ≤ 1 →
    (∀ t : Fin 2 → ℝ, |t 0| ≤ A → |t 1| ≤ A →
      ‖Smoothing.transform μ t - Characteristic.normalCF ((t 0)^2+(t 1)^2+2*t 0*t 1*r)‖ ≤ 1/A) →
    Pair.centered μ Independent.p ≤ Independent.p*(1-Independent.p)*r^2 + ε ∧
    μ.real (Pair.band {0}) - (∫ x, Ideal.clip x ∂Ideal.first μ) ≤
      Independent.p - 2*gaussianPDFReal 0 1 1 + ε ∧
    |(∫ x, Ideal.clip x ∂Ideal.first μ) - 2 * gaussianPDFReal 0 1 1| ≤ ε :=
  compactness ε he

theorem uniform (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ] (r : ℝ),
    |r| ≤ 1 →
    (∀ t : Fin 2 → ℝ, |t 0| ≤ A → |t 1| ≤ A →
      ‖Smoothing.transform μ t - Characteristic.normalCF ((t 0)^2+(t 1)^2+2*t 0*t 1*r)‖ ≤ 1/A) →
    Pair.centered μ Independent.p ≤ Independent.p*(1-Independent.p)*r^2 + ε ∧
    μ.real (Pair.band {0}) - (∫ x, Ideal.clip x ∂Ideal.first μ) ≤
      Independent.p - 2*gaussianPDFReal 0 1 1 + ε := by
  obtain ⟨A,hA,h⟩ := uniform_all ε he
  refine ⟨A,hA,?_⟩
  intro μ _ r hr hc
  exact ⟨(h μ r hr hc).1,(h μ r hr hc).2.1⟩

end GP.UniformBand
