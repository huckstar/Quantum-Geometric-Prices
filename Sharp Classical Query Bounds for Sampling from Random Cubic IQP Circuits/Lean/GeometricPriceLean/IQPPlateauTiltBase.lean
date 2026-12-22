import GeometricPriceLean.IQPPlateauBase

/-!
# A normalized positive tent over the standard Gaussian

For c sampled from the desired shift law, place a tent at c/α. Adding
a small positive constant to the tent before normalizing gives uniform
bounds and full support, even for unbounded c. The cost of this constant
tends to zero pointwise in c.
-/
noncomputable section
namespace GP.Plateau.Tent
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
variable {r w : ℝ}

def tent (r c x : ℝ) := max (r - |α*x-c|) 0
def mass (r c : ℝ) := ∫ x, tent r c x ∂gaussianReal 0 1
def ratio (r w c x : ℝ) := (tent r c x + w) / (mass r c + w)
def toll (r w c : ℝ) := w / (mass r c + w)

theorem a_pos : 0 < α := Real.sqrt_pos.mpr (by norm_num)

theorem bound (hr : 0 < r) (c x : ℝ) : 0 ≤ tent r c x ∧ tent r c x ≤ r :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (abs_nonneg _)) hr.le⟩

theorem bounded_integrable {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {g : T → ℝ} {L : ℝ} (hg : Measurable g)
    (hl : ∀ x, 0 ≤ g x ∧ g x ≤ L) : Integrable g μ := by
  refine (integrable_const L).mono' hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hl x).1]
  exact (hl x).2

theorem tent_int (hr : 0 < r) (c : ℝ) : Integrable (tent r c) (gaussianReal 0 1) :=
  bounded_integrable (by unfold tent; fun_prop) (bound hr c)

theorem m_pos (hr : 0 < r) (c : ℝ) : 0 < mass r c := by
  have hi := tent_int hr c
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
  simp only [toReal_gaussianPDF] at hi
  rw [mass, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have ht : tent r c (c / α) = r := by
    rw [tent,mul_div_cancel₀ _ a_pos.ne',sub_self,abs_zero,sub_zero,max_eq_left hr.le]
  apply integral_pos_of_integrable_nonneg_nonzero (x := c / α) _ hi
  · exact fun x => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (bound hr c x).1
  · rw [smul_eq_mul,ht]
    exact (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) hr).ne'
  · simp only [smul_eq_mul,gaussianPDFReal,tent]
    fun_prop

theorem difference {μ : Measure ℝ} [IsProbabilityMeasure μ] {f g : ℝ → ℝ}
    {L : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hb : ∀ x, |f x-g x| ≤ L) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ L := by
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans (le_trans
    (integral_mono (hf.sub hg).abs (integrable_const L) hb) ?_)
  simp

theorem m_cont (hr : 0 < r) : Continuous (mass r) := by
  suffices LipschitzWith 1 (mass r) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro c d
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  apply difference (tent_int hr c) (tent_int hr d)
  intro x
  refine (abs_sup_sub_sup_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]

theorem toll_cont (hr : 0 < r) (hw : 0 < w) : Continuous (toll r w) :=
  continuous_const.div ((m_cont hr).add continuous_const)
    (fun c => (add_pos (m_pos hr c) hw).ne')

theorem toll_bound (hr : 0 < r) (hw : 0 < w) (c : ℝ) :
    0 ≤ toll r w c ∧ toll r w c ≤ 1 :=
  ⟨div_nonneg hw.le (add_pos (m_pos hr c) hw).le,
    div_le_one_of_le₀ (le_add_of_nonneg_left (m_pos hr c).le) (add_pos (m_pos hr c) hw).le⟩

theorem toll_small (ν : Measure ℝ) [IsProbabilityMeasure ν] (hr : 0 < r)
    {ε : ℝ} (he : 0 < ε) : ∃ w : ℝ, 0 < w ∧ (∫ c, toll r w c ∂ν) ≤ ε := by
  let v (n : ℕ) := 1 / ((n:ℝ)+1)
  have hv (n) : 0 < v n := by unfold v; positivity
  have hv' : Tendsto v atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (c : ℝ) : Tendsto (fun n => toll r (v n) c) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => mass r c) atTop (𝓝 (mass r c)) := tendsto_const_nhds
    simpa only [zero_div,toll] using hv'.div (hc.add hv') (by simpa using (m_pos hr c).ne')
  have h : Tendsto (fun n => ∫ c, toll r (v n) c ∂ν) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n =>
      (toll_cont hr (hv n)).aestronglyMeasurable) (integrable_const _) ?_ (ae_of_all _ hh)
    exact fun n => ae_of_all _ fun c => by
      rw [Real.norm_eq_abs,abs_of_nonneg (toll_bound hr (hv n) c).1]
      exact (toll_bound hr (hv n) c).2
  rw [integral_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds he)).exists
  exact ⟨v n,hv n,hn.le⟩

end GP.Plateau.Tent
