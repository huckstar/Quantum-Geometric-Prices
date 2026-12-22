import GeometricPriceLean.IQPSmoothedTV

/-! Gaussian displacement beyond a coordinate box, with a separate
variance in each direction and no restriction on the center. -/

namespace GP.Smoothing
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
variable {ι : Type*} [Fintype ι]

private theorem marginal_at_zero (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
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

private theorem tail_at_zero (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ a in outside r, kernel v 0 a) ≤ ∑ i : ι, 2 * Real.exp (-(v i : ℝ)⁻¹ * r^2 / 2) := by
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
    rw [integral_indicator (hm i), marginal_at_zero v hv i r]
    have hh := frequency_tail (v i)⁻¹ (inv_pos.mpr (hv i)) hr
    rw [inv_inv, NNReal.coe_inv] at hh
    exact hh

/-- Probability of a displacement of more than r in some coordinate. -/
theorem shift_tail (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) {r : ℝ} (hr : 0 ≤ r) (z : ι → ℝ) :
    (∫ a in {a | a - z ∈ outside r}, kernel v z a) ≤
      ∑ i, 2 * Real.exp (-(v i : ℝ)⁻¹ * r^2 / 2) := by
  have hm : MeasurableSet {a | a - z ∈ outside r} :=
    (outside_measurable r).preimage (measurable_id.sub_const z)
  refine le_trans ?_ (tail_at_zero v hv hr)
  rw [← integral_indicator hm, ← integral_indicator (outside_measurable r),
    ← integral_sub_right_eq_self ((outside r).indicator (kernel v 0)) z]
  apply le_of_eq
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have heq : kernel v 0 (x-z) = kernel v z x := by
    simp only [kernel, gaussianPDFReal, Pi.sub_apply, Pi.zero_apply, sub_zero]
  by_cases hx : x-z ∈ outside r
  · simp [hx, heq]
  · simp [hx]

end
end GP.Smoothing
