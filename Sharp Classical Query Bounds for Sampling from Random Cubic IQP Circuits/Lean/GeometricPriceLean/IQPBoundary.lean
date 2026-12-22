import GeometricPriceLean.IQPSmoothedTV

/-!
# Boundary layers of coordinate strips

The union bound uses standard normal marginals only. In particular,
the reference measure may be singular and coordinates may be repeated.
-/

noncomputable section

namespace GP.Bands

open MeasureTheory ProbabilityTheory Set

def strip {ι : Type} (S : Finset ι) (r : ℝ) : Set (ι → ℝ) :=
  {z | ∀ i ∈ S, |z i| ≤ r}

theorem strip_measurable {ι : Type} [Fintype ι] (S : Finset ι) (r : ℝ) :
    MeasurableSet (strip S r) := by
  have he : strip S r = ⋂ i ∈ (S : Set ι), {z : ι → ℝ | |z i| ≤ r} := by
    ext z
    simp [strip]
  rw [he]
  exact MeasurableSet.biInter (Set.to_countable _) fun i _ =>
    measurableSet_le (measurable_pi_apply i).abs measurable_const

theorem unit_density_bound (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hc : 1 ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith only [Real.two_le_pi])
  exact mul_le_one₀ (inv_le_one_of_one_le₀ hc) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg x]))

theorem unit_interval {a b : ℝ} (h : a ≤ b) :
    (gaussianReal 0 1).real (Icc a b) ≤ b - a := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) :=
    integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have hb := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    hi measurableSet_Icc (fun x _ => unit_density_bound x)
  simpa only [setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Icc_of_le h] using hb

theorem boundary {ι : Type} [Fintype ι] (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (hn : ∀ i, ν.map (fun z => z i) = gaussianReal 0 1)
    (S : Finset ι) {r s : ℝ} (h : r ≤ s) :
    ν.real (strip S s) ≤ ν.real (strip S r) + 2 * Fintype.card ι * (s-r) := by
  let shell := Icc r s ∪ Icc (-s) (-r)
  let event := fun i : ι => (fun z : ι → ℝ => z i) ⁻¹' shell
  have hs : MeasurableSet shell := measurableSet_Icc.union measurableSet_Icc
  have bound (i : ι) : ν.real (event i) ≤ 2 * (s-r) := by
    have he : ν.real (event i) = (gaussianReal 0 1).real shell := by
      rw [← hn i, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_pi_apply i) hs]
    rw [he]
    refine le_trans (measureReal_union_le _ _) ?_
    linarith only [unit_interval h, unit_interval (neg_le_neg h)]
  have sub : strip S s ⊆ strip S r ∪ ⋃ i, event i := by
    intro z hz
    by_cases hr : z ∈ strip S r
    · exact Or.inl hr
    right
    simp only [strip, mem_setOf_eq] at hr
    push_neg at hr
    obtain ⟨i, hi, hr⟩ := hr
    have hi' := hz i hi
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change z i ∈ Icc r s ∪ Icc (-s) (-r)
    rcases le_total 0 (z i) with hp | hp
    · rw [abs_of_nonneg hp] at hr hi'
      exact Or.inl ⟨hr.le, hi'⟩
    · rw [abs_of_nonpos hp] at hr hi'
      exact Or.inr ⟨by linarith only [hi'], by linarith only [hr]⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_iUnion_fintype_le event).trans ?_)))
  refine (Finset.sum_le_sum (fun i _ => bound i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end GP.Bands
