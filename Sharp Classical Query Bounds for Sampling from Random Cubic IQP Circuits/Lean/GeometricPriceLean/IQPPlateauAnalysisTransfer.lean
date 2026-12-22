import GeometricPriceLean.IQPPlateauAnalysis

/-! Two-sided comparison for fixed, bounded Lipschitz tests of any fixed
number of orthonormal rows. The dimension threshold is uniform in the rows. -/

noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Paths GP.Comparison GP.Moments GP.Pisier
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal

private theorem layers {α : Type} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : α → ℝ} {B e : ℝ} (hB : 0 ≤ B)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hg' : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (h : ∀ t, μ.real {x | t ≤ f x} ≤ ν.real {x | t ≤ g x} + e) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂ν) + B*e := by
  have hi (ρ : Measure α) [IsProbabilityMeasure ρ] (F : α → ℝ) :
      IntegrableOn (fun t => ρ.real {x | t ≤ F x}) (Ioc (0:ℝ) B) := by
    have ha : Antitone (fun t => ρ.real {x | t ≤ F x}) :=
      fun _ _ htt => measureReal_mono (fun _ hx => htt.trans hx)
    exact ((ha.antitoneOn (Icc 0 B)).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have he : IntegrableOn (fun _ => e) (Ioc (0:ℝ) B) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  rw [hf.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (hf' x).1)
        (ae_of_all _ fun x => (hf' x).2),
      hg.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (hg' x).1)
        (ae_of_all _ fun x => (hg' x).2)]
  have heq : (∫ _ in Ioc (0:ℝ) B, e) = B * e := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hB]
  rw [← heq, ← integral_add (hi ν g) he]
  exact setIntegral_mono_on (hi μ f) ((hi ν g).add he) measurableSet_Ioc (fun t _ => h t)

private theorem bounded_int {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {F : α → ℝ} {B : ℝ} (hf : Measurable F)
    (h : ∀ z, 0 ≤ F z ∧ F z ≤ B) : Integrable F μ := by
  refine (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h z).1]
  exact (h z).2

private theorem cost_zero (B K : ℝ) :
    Tendsto (fun m => 4*K/Real.sqrt (size m) +
      (B + 4*K/Real.sqrt (size m))*Real.exp (-(size m))) atTop (nhds 0) := by
  have hs : Tendsto (fun m => Real.sqrt (size m)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp size_grows
  have h : Tendsto (fun m => 4*K/Real.sqrt (size m)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hs
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp size_grows)
  simpa only [Function.comp_def, mul_zero, add_zero] using h.add ((h.const_add B).mul he)

private theorem upper {A : Type} [MeasurableSpace A]
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → ℝ} {B d e : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hf : Measurable f) (hr : ∀ z, 0 ≤ f z ∧ f z ≤ B)
    (h : ∀ η, μ.real {z | η + d ≤ |f z|} ≤ ν.real {z | η ≤ |f z|} + e) :
    (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) + (d + (B+d)*e) := by
  have hfμ := bounded_int μ hf hr
  have hfν := bounded_int ν hf hr
  have hh : (∫ x, f x ∂μ) ≤ (∫ x, f x + d ∂ν) + (B+d)*e := by
    refine layers μ ν (add_nonneg hB hd) hfμ (hfν.add (integrable_const d))
      (fun x => ⟨(hr x).1, (hr x).2.trans (le_add_of_nonneg_right hd)⟩)
      (fun x => ⟨add_nonneg (hr x).1 hd, add_le_add (hr x).2 le_rfl⟩) ?_
    intro t
    simpa only [sub_add_cancel, abs_of_nonneg (hr _).1, sub_le_iff_le_add] using h (t-d)
  rw [integral_add hfν (integrable_const d),integral_const,measureReal_univ_eq_one,one_smul,
    add_assoc] at hh
  exact hh

variable {ι : Type} [Fintype ι]

def Nice (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (B : ℝ) (K : ℝ≥0), 0 ≤ B ∧ (∀ x, 0 ≤ f x ∧ f x ≤ B) ∧ LipschitzWith K f

theorem Nice.measurable {f : (ι → ℝ) → ℝ} (hf : Nice f) : Measurable f := by
  obtain ⟨_,_,_,_,hl⟩ := hf
  exact hl.continuous.measurable

theorem Nice.integrable {f : (ι → ℝ) → ℝ} (hf : Nice f)
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] : Integrable f μ := by
  obtain ⟨_,_,_,hr,hl⟩ := hf
  exact bounded_int μ hl.continuous.measurable hr

theorem uniform {f : (ι → ℝ) → ℝ} (hf : Nice f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ b : ι → Site m → ℝ, (∀ i, UnitRow (b i)) →
      (∀ i j, i ≠ j → Orth (b i) (b j)) →
        |(𝔼 X, f (fun i => sumPhase (b i) X)) - (∫ z, f z ∂standard ι)| ≤ ε := by
  classical
  obtain ⟨B,K,hB,hr,hl⟩ := hf
  filter_upwards [size_grows.eventually (eventually_ge_atTop 64),
    size_grows.eventually (eventually_ge_atTop (Fintype.card ι : ℝ)),
    (cost_zero B K).eventually_lt_const he] with m hu hd he'
  intro b hn ho
  have hm : size m ^ 100 = m := by rw [size_power]; norm_num
  have horth : ∀ i j, ∑ x, b i x * b j x = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst j
      simpa only [sq,if_true] using (hn i).1
    · rw [if_neg h]
      exact ho i j h
  have hc := hl.continuous.measurable
  have hK : 0 ≤ (K:ℝ) := K.prop
  have hstep : ∀ x y, |f x - f y| ≤ (K:ℝ) * ‖x-y‖ := by
    simpa only [Real.norm_eq_abs] using lipschitzWith_iff_norm_sub_le.mp hl
  have hstep' (x y : ι → ℝ) : |(B - f x) - (B - f y)| ≤ (K:ℝ)*‖x-y‖ := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hstep _ _
  have h₁ := upper (PhaseLaw.law b) (Reference.law b) hB
    (by positivity : 0 ≤ 4*K/Real.sqrt (size m)) hc hr
    (desmooth _ hu hm hd b (fun i => (hn i).1) (fun i => (hn i).2) f hc K hK hstep)
  have h₂ := upper (PhaseLaw.law b) (Reference.law b) hB
    (by positivity : 0 ≤ 4*K/Real.sqrt (size m)) (measurable_const.sub hc)
    (fun x => ⟨sub_nonneg.mpr (hr x).2, sub_le_self _ (hr x).1⟩)
    (desmooth _ hu hm hd b (fun i => (hn i).1) (fun i => (hn i).2)
      (fun z => B - f z) (measurable_const.sub hc) K hK hstep')
  rw [integral_sub (integrable_const B) (bounded_int _ hc hr),
    integral_sub (integrable_const B) (bounded_int _ hc hr)] at h₂
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at h₂
  rw [← Reference.law_of_orthonormal b horth,← PhaseLaw.integral b f hc,abs_le]
  constructor <;> linarith only [h₁,h₂,he']

end GP.Plateau
