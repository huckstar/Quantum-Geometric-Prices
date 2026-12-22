import GeometricPriceLean.IQPBands

/-! Weak convergence of strips via Gaussian regularization.
    Only the limiting law needs continuous Gaussian marginals. -/

noncomputable section
namespace GP.Bands
open GP.Smoothing GP.Comparison
open MeasureTheory ProbabilityTheory Filter Complex
open scoped NNReal

variable {ι : Type} [Fintype ι]
    (μ : ℕ → Measure (ι → ℝ)) (ν : Measure (ι → ℝ))
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]

theorem transform_measurable (π : Measure (ι → ℝ)) [IsProbabilityMeasure π] :
    StronglyMeasurable (transform π) := by
  have hc : Continuous (fun p : (ι → ℝ) × (ι → ℝ) =>
      Complex.exp (((∑ i, p.1 i * p.2 i : ℝ) : ℂ) * I)) := by fun_prop
  exact hc.stronglyMeasurable.integral_prod_right' (ν := π)

theorem density_limit (ht : ∀ t, Tendsto (fun n => transform (μ n) t) atTop
    (nhds (transform ν t))) (v : ι → ℝ≥0) (a : ι → ℝ) :
    Tendsto (fun n => density (μ n) v a) atTop (nhds (density ν v a)) := by
  rw [← Filter.tendsto_ofReal_iff]
  simp only [Function.comp_def, density_transform]
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact ((show Continuous (fun t : ι → ℝ =>
      Complex.exp (((∑ i, t i * (-a i) : ℝ) : ℂ) * I)) by fun_prop).stronglyMeasurable.mul
      (transform_measurable (μ n))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro t
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact transform_norm _ _
  · exact ae_of_all _ fun t => (ht t).const_mul _


theorem tv_limit (ht : ∀ t, Tendsto (fun n => transform (μ n) t) atTop
    (nhds (transform ν t))) (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i) :
    Tendsto (fun n => ∫ a, |density (μ n) v a - density ν v a|) atTop (nhds 0) := by
  let d := fun n a => density (μ n) v a - density ν v a
  have hi (n : ℕ) : Integrable (d n) :=
    (density_integrable _ v hv).sub (density_integrable _ v hv)
  have he (n : ℕ) : (∫ a, |d n a| - d n a) = ∫ a, |d n a| := by
    rw [integral_sub (hi n).abs (hi n)]
    unfold d
    rw [integral_sub (density_integrable _ v hv) (density_integrable _ v hv),
      density_mass _ v hv, density_mass _ v hv, sub_self, sub_zero]
  change Tendsto (fun n => ∫ a, |d n a|) atTop (nhds 0)
  simp_rw [← he]
  have hz : (0:ℝ) = ∫ _a : ι → ℝ, (0:ℝ) := by simp
  conv => rhs; rw [hz]
  refine tendsto_integral_of_dominated_convergence (fun a => 2 * density ν v a)
    (fun n => ((hi n).abs.sub (hi n)).aestronglyMeasurable)
    ((density_integrable ν v hv).const_mul _) ?_ ?_
  · intro n
    apply ae_of_all
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_abs_self _))]
    unfold d
    have h := abs_sub (density (μ n) v a) (density ν v a)
    rw [abs_of_nonneg (density_nonneg _ _ _),abs_of_nonneg (density_nonneg _ _ _)] at h
    dsimp only
    linarith only [h]
  · apply ae_of_all
    intro a
    have hd := (density_limit μ ν ht v a).sub_const (density ν v a)
    simpa [d] using hd.abs.sub hd

/-- The limiting Gaussian law may be singular. -/
theorem strip_limit (hn : ∀ i, ν.map (fun z => z i) = gaussianReal 0 1)
    (ht : ∀ t, Tendsto (fun n => transform (μ n) t) atTop (nhds (transform ν t)))
    (S : Finset ι) (r : ℝ) :
    Tendsto (fun n => (μ n).real (strip S r)) atTop (nhds (ν.real (strip S r))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let D := (Fintype.card ι : ℝ)
  have he : Tendsto (fun u : ℝ => Real.exp (-u/2)) atTop (nhds 0) := by
    have hh := (tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id
    simpa only [Function.comp_def, neg_div] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)
  have ha := (he.const_mul (4*D)).add
    ((tendsto_const_nhds (x := 4 * D)).div_atTop (show Tendsto Real.sqrt atTop atTop from by
      change Tendsto (fun x => Real.sqrt x) atTop atTop
      simp only [Real.sqrt_eq_rpow]
      exact tendsto_rpow_atTop (by norm_num)))
  rw [mul_zero,add_zero] at ha
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop 64).and
    (ha.eventually (gt_mem_nhds (half_pos hε)))).exists
  have hh : 0 < u := by linarith only [hu]
  have hv : 0 < noise u := show (0:ℝ) < 1 / u^2 by positivity
  filter_upwards [(tv_limit μ ν ht (fun _ => noise u) (fun _ => hv)).eventually
    (gt_mem_nhds (half_pos hε))] with n hn'
  rw [Real.dist_eq]
  refine (band_bound (μ n) ν hn u hu S r).trans_lt ?_
  dsimp [D] at hu' hn'
  linarith only [hu',hn']

end GP.Bands
