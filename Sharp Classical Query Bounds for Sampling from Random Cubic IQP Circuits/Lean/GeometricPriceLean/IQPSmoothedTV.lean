import GeometricPriceLean.IQPSmoothing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# From a uniform density bound to a TV bound

The smoothed densities are normalized by Fubini. Integrating the deficit
of the first law relative to the second on a box and its complement
requires a tail estimate only for the second law.
-/

namespace GP.Smoothing
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

variable {ι : Type*} [Fintype ι] (μ ν : Measure (ι → ℝ))
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def kernel (v : ι → ℝ≥0) (z a : ι → ℝ) := ∏ i, gaussianPDFReal (z i) (v i) (a i)

theorem kernel_nonneg (v : ι → ℝ≥0) (z a : ι → ℝ) : 0 ≤ kernel v z a :=
  Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)

theorem kernel_integrable (v : ι → ℝ≥0) (z : ι → ℝ) : Integrable (kernel v z) :=
  Integrable.fintype_prod (f := fun i => gaussianPDFReal (z i) (v i))
    (fun _ => integrable_gaussianPDFReal _ _)

theorem kernel_mass (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (z : ι → ℝ) :
    (∫ a, kernel v z a) = 1 := by
  unfold kernel
  rw [integral_fintype_prod_eq_prod ι (fun i => gaussianPDFReal (z i) (v i))]
  exact Finset.prod_eq_one (fun i _ => integral_gaussianPDFReal_eq_one _ (hv i).ne')

theorem joint_integrability (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    Integrable (Function.uncurry (kernel v)) (μ.prod volume) := by
  have hc : Continuous (Function.uncurry (kernel v)) := by
    unfold Function.uncurry kernel gaussianPDFReal
    fun_prop
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun z => kernel_integrable v z), ?_⟩
  have heq (z : ι → ℝ) : (∫ a, ‖kernel v z a‖) = 1 := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _ _ _), kernel_mass v hv]
  simp only [Function.uncurry_apply_pair, heq]
  exact integrable_const _

theorem density_integrable (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    Integrable (density μ v) :=
  (joint_integrability μ v hv).integral_prod_right

theorem density_mass (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    (∫ a, density μ v a) = 1 := by
  change (∫ a, ∫ z, kernel v z a ∂μ) = 1
  rw [← integral_integral_swap (joint_integrability μ v hv)]
  simp only [kernel_mass v hv, integral_const, measureReal_univ_eq_one, one_smul]

omit [IsProbabilityMeasure μ] in
theorem density_nonneg (v : ι → ℝ≥0) (a : ι → ℝ) : 0 ≤ density μ v a :=
  integral_nonneg (fun z => kernel_nonneg v z a)

def box (ι : Type*) (L : ℝ) : Set (ι → ℝ) := Icc (fun _ => -L) (fun _ => L)

theorem box_volume {L : ℝ} (hL : 0 ≤ L) :
    volume.real (box ι L) = (2*L)^Fintype.card ι := by
  have hle : (fun _ : ι => -L) ≤ (fun _ => L) := fun _ => neg_le_self hL
  rw [measureReal_def, box, Real.volume_Icc_pi_toReal hle]
  simp only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ]

/-- One-sided tail reduction for any two normalized densities. -/
theorem density_to_tv (f g : (ι → ℝ) → ℝ)
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ a, 0 ≤ g a)
    (hf1 : (∫ a, f a) = 1) (hg1 : (∫ a, g a) = 1)
    {L δ : ℝ} (hL : 0 ≤ L)
    (hd : ∀ a ∈ box ι L, |f a - g a| ≤ δ) :
    (∫ a, |f a - g a|) / 2 ≤
      (2*L)^Fintype.card ι * δ + ∫ a in (box ι L)ᶜ, g a := by
  let S := box ι L
  let d := fun a => f a - g a
  have hs : MeasurableSet S := measurableSet_Icc
  have hi : Integrable d := hf.sub hg
  have hδ : IntegrableOn (fun _ => 2*δ) S :=
    integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have h1 : (∫ a in S, |d a|) ≤ ∫ a in S, d a + 2*δ := by
    refine setIntegral_mono_on hi.abs.integrableOn (hi.integrableOn.add hδ) hs ?_
    intro a ha
    dsimp [d]
    linarith only [hd a ha, neg_le_abs (f a - g a)]
  have h2 : (∫ a in Sᶜ, |d a|) ≤ ∫ a in Sᶜ, d a + 2*g a := by
    refine setIntegral_mono_on hi.abs.integrableOn
      (hi.integrableOn.add (hg.const_mul 2).integrableOn) hs.compl ?_
    intro a _
    dsimp [d]
    rw [abs_le]
    constructor <;> linarith only [hf0 a, hg0 a]
  rw [integral_add hi.integrableOn hδ, setIntegral_const, smul_eq_mul] at h1
  rw [integral_add hi.integrableOn (hg.const_mul 2).integrableOn, integral_const_mul] at h2
  have h3 := integral_add_compl hs hi
  have hz : (∫ a, d a) = 0 := by
    unfold d
    rw [integral_sub hf hg, hf1, hg1, sub_self]
  rw [hz] at h3
  have hvol : volume.real S = (2*L)^Fintype.card ι := box_volume hL
  rw [hvol] at h1
  change (∫ a, |d a|) / 2 ≤ (2*L)^Fintype.card ι * δ + ∫ a in Sᶜ, g a
  rw [← integral_add_compl hs hi.abs]
  linarith only [h1, h2, h3]

omit [Fintype ι] in
private theorem box_compl (L : ℝ) : (box ι L)ᶜ = outside L := by
  ext t
  simp only [box, mem_compl_iff, mem_Icc, outside, mem_iUnion, mem_setOf_eq]
  constructor
  · intro h
    by_contra! hh
    exact h ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩
  · rintro ⟨i, hi⟩ ⟨hl, hu⟩
    exact not_le_of_gt hi (abs_le.mpr ⟨hl i, hu i⟩)

private theorem tail_unit {w : ℝ≥0} (hw : 0 < w) (hw1 : w ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 w).real {x | r < |x|} ≤ 2 * Real.exp (-(r^2)/2) := by
  have hh := frequency_tail w⁻¹ (inv_pos.mpr hw) hr
  rw [inv_inv, NNReal.coe_inv] at hh
  have hi : 1 ≤ (w : ℝ)⁻¹ :=
    (one_le_inv₀ (NNReal.coe_pos.mpr hw)).mpr (by exact_mod_cast hw1)
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg r)]

private theorem kernel_marginal (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (i : ι) (r : ℝ) :
    (∫ a in {t | r < |t i|}, kernel v 0 a) = (gaussianReal 0 (v i)).real {t | r < |t|} := by
  classical
  let s := {t : ℝ | r < |t|}
  let S := {t : ι → ℝ | r < |t i|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_id.abs
  let f := fun (j : ι) (x : ℝ) =>
    (if j = i then s.indicator (fun _ => (1:ℝ)) x else 1) * gaussianPDFReal 0 (v j) x
  have heq (a : ι → ℝ) : S.indicator (kernel v 0) a = ∏ j, f j (a j) := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    by_cases h : r < |a i|
    · simp [S, s, h, kernel]
    · simp [S, s, h]
  change (∫ a in S, kernel v 0 a) = _
  rw [← integral_indicator hS]
  simp_rw [heq]
  rw [integral_fintype_prod_eq_prod ι f, Finset.prod_eq_single i]
  · have hi (x : ℝ) : f i x = s.indicator (gaussianPDFReal 0 (v i)) x := by
      by_cases h : x ∈ s <;> simp [f, h]
    simp_rw [hi]
    rw [integral_indicator hs, measureReal_def, gaussianReal_apply_eq_integral _ (hv i).ne',
      ENNReal.toReal_ofReal]
    exact integral_nonneg (gaussianPDFReal_nonneg _ _)
  · intro j _ hj
    simp only [f, if_neg hj, one_mul]
    exact integral_gaussianPDFReal_eq_one _ (hv j).ne'
  · simp

private theorem kernel_tail (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (hv1 : ∀ i, v i ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ a in outside r, kernel v 0 a) ≤ ∑ _i : ι, 2 * Real.exp (-(r^2)/2) := by
  let S := fun i : ι => {t : ι → ℝ | r < |t i|}
  have hm (i : ι) : MeasurableSet (S i) :=
    measurableSet_lt measurable_const (measurable_pi_apply i).abs
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable ((S i).indicator (kernel v 0)) :=
    (kernel_integrable v 0).indicator (hm i)
  rw [← integral_indicator (outside_measurable r)]
  refine (integral_mono ((kernel_integrable v 0).indicator (outside_measurable r))
    (integrable_finset_sum _ hi) ?_).trans ?_
  · intro x
    have hn (i : ι) (_ : i ∈ Finset.univ) :
        0 ≤ (S i).indicator (kernel v 0) x :=
      indicator_nonneg (fun x _ => kernel_nonneg _ _ _) _
    by_cases h : x ∈ outside r
    · rw [indicator_of_mem h]
      obtain ⟨i, hx⟩ := mem_iUnion.mp h
      have hi' := Finset.single_le_sum hn (Finset.mem_univ i)
      rwa [indicator_of_mem (show x ∈ S i from hx)] at hi'
    · rw [indicator_of_not_mem h]
      exact Finset.sum_nonneg hn
  · rw [integral_finset_sum _ hi]
    apply Finset.sum_le_sum
    intro i _
    rw [integral_indicator (hm i), kernel_marginal v hv i r]
    exact tail_unit (hv i) (hv1 i) hr

private theorem reference_tail (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (hv1 : ∀ i, v i ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (z : ι → ℝ) :
    (∫ a in outside L, kernel v z a) ≤
      (outside (L/2)).indicator (fun _ => (1:ℝ)) z + ∑ _i : ι, 2 * Real.exp (-(L^2)/8) := by
  by_cases h : z ∈ outside (L/2)
  · rw [indicator_of_mem h]
    have h1 : (∫ a in outside L, kernel v z a) ≤ ∫ a, kernel v z a := by
      rw [← integral_indicator (outside_measurable L)]
      apply integral_mono ((kernel_integrable v z).indicator (outside_measurable L))
        (kernel_integrable v z)
      intro x
      by_cases hx : x ∈ outside L
      · rw [indicator_of_mem hx]
      · rw [indicator_of_not_mem hx]
        exact kernel_nonneg _ _ _
    rw [kernel_mass v hv] at h1
    exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity)))
  · rw [indicator_of_not_mem h, zero_add]
    have ht := kernel_tail v hv hv1 (show 0 ≤ L/2 by linarith)
    rw [show -((L/2)^2)/2 = -(L^2)/8 by ring] at ht
    refine le_trans ?_ ht
    rw [← integral_indicator (outside_measurable L), ← integral_indicator (outside_measurable (L/2)),
      ← integral_sub_right_eq_self ((outside (L/2)).indicator (kernel v 0)) z]
    have heq (x : ι → ℝ) : kernel v 0 (x-z) = kernel v z x := by
      simp only [kernel, gaussianPDFReal, Pi.sub_apply, Pi.zero_apply, sub_zero]
    apply integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg (fun x _ =>
      kernel_nonneg _ _ _))) (((kernel_integrable v 0).indicator
      (outside_measurable (L/2))).comp_sub_right z)
    apply ae_of_all
    intro x
    by_cases hx : x ∈ outside L
    · have hz : x-z ∈ outside (L/2) := by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        have hz' : |z i| ≤ L/2 := le_of_not_gt (fun hh => h (mem_iUnion_of_mem i hh))
        refine mem_iUnion_of_mem i ?_
        change L/2 < |x i - z i|
        have hxi : L < |x i| := hi
        linarith [abs_sub_abs_le_abs_sub (x i) (z i)]
      dsimp only
      rw [indicator_of_mem hx, indicator_of_mem hz, heq]
    · rw [indicator_of_not_mem hx]
      exact indicator_nonneg (fun _ _ => kernel_nonneg _ _ _) _

omit [IsProbabilityMeasure ν] in
private theorem standard_tail {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ i, ν.map (fun z => z i) = gaussianReal 0 1) :
    ν.real (outside r) ≤ ∑ _i : ι, 2 * Real.exp (-(r^2)/2) := by
  apply (measureReal_iUnion_fintype_le _).trans
  apply Finset.sum_le_sum
  intro i _
  have h := tail_unit (w := 1) zero_lt_one le_rfl hr
  have hh : MeasurableSet {x : ℝ | r < |x|} := measurableSet_lt measurable_const measurable_id.abs
  rw [← hn i, measureReal_def, Measure.map_apply (measurable_pi_apply i) hh] at h
  exact h

/-- The reference coordinates need only have standard Gaussian marginals.
They need not be independent, or even have a joint density before smoothing. -/
theorem smoothed_tail (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (hv1 : ∀ i, v i ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hn : ∀ i, ν.map (fun z => z i) = gaussianReal 0 1) :
    (∫ a in (box ι L)ᶜ, density ν v a) ≤
      ∑ _i : ι, 4 * Real.exp (-(L^2)/8) := by
  let S := outside (ι := ι) L
  let C := ∑ _i : ι, 2 * Real.exp (-(L^2)/8)
  have hj : Integrable (Function.uncurry (kernel v)) (ν.prod (volume.restrict S)) := by
    have hh := (joint_integrability ν v hv).restrict (s := (Set.univ ×ˢ S))
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hh
    exact hh
  rw [box_compl]
  change (∫ a in S, ∫ z, kernel v z a ∂ν) ≤ _
  rw [← integral_integral_swap hj]
  have hm := outside_measurable (ι := ι) (L/2)
  have hi := (integrable_const (μ := ν) (1:ℝ)).indicator hm
  have hc := integrable_const (μ := ν) C
  refine (integral_mono hj.integral_prod_left (hi.add hc)
    (reference_tail v hv hv1 hL)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hc, integral_indicator_const _ hm, integral_const,
    measureReal_univ_eq_one, one_smul, smul_eq_mul, mul_one]
  have h := standard_tail ν (show 0 ≤ L / 2 by linarith) hn
  rw [show -((L / 2)^2) / 2 = -(L^2)/8 by ring] at h
  refine (add_le_add h (le_refl C)).trans_eq ?_
  unfold C
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Finite total variation estimate for Gaussian-smoothed laws, from
characteristic functions on a box of radius R. The physical-space
cutoff L is independent of the frequency cutoff R. -/
theorem smoothed_tv_bound (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) (hv1 : ∀ i, v i ≤ 1)
    {L R ε : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (he : 0 ≤ ε)
    (hn : ∀ i, ν.map (fun z => z i) = gaussianReal 0 1)
    (ht : ∀ t : ι → ℝ, (∀ i, |t i| ≤ R) → ‖transform μ t - transform ν t‖ ≤ ε) :
    (∫ a, |density μ v a - density ν v a|) / 2 ≤
      (2*L)^Fintype.card ι * (peak v * (ε + 2 * ∑ i, 2 * Real.exp (-(v i : ℝ) * R^2 / 2))) +
      ∑ _i : ι, 4 * Real.exp (-(L^2)/8) := by
  refine (density_to_tv _ _ (density_integrable μ v hv) (density_integrable ν v hv)
    (density_nonneg μ v) (density_nonneg ν v) (density_mass μ v hv) (density_mass ν v hv)
    hL (fun a _ => box_density_bound μ ν v hv hR he ht a)).trans ?_
  exact add_le_add le_rfl (smoothed_tail ν v hv hv1 hL hn)

/-- Equal noise variance w on all coordinates. -/
theorem common_smoothed_tv (w : ℝ≥0) (hw : 0 < w) (hw1 : w ≤ 1)
    {L R ε : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (he : 0 ≤ ε)
    (hn : ∀ i, ν.map (fun z => z i) = gaussianReal 0 1)
    (ht : ∀ t : ι → ℝ, (∀ i, |t i| ≤ R) → ‖transform μ t - transform ν t‖ ≤ ε) :
    (∫ a, |density μ (fun _ => w) a - density ν (fun _ => w) a|) / 2 ≤
      (2*L)^Fintype.card ι * ((Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹)^Fintype.card ι *
      (ε + 4 * Fintype.card ι * Real.exp (-(w : ℝ) * R^2 / 2)) +
      4 * Fintype.card ι * Real.exp (-(L^2)/8) := by
  refine (smoothed_tv_bound μ ν (fun _ => w) (fun _ => hw) (fun _ => hw1) hL hR he hn ht).trans_eq ?_
  simp only [peak, Finset.prod_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end
end GP.Smoothing
