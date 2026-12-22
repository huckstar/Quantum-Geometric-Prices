import GeometricPriceLean.IQPTarget

/-! An interior Lipschitz approximation to the variation witness.
Boundary points carry no mass under the target law. -/

noncomputable section
namespace GP.EventApprox
open MeasureTheory GP.Variation Set Filter Metric
open scoped Topology


private def pair (a b : ℝ) := Ioo a b ∪ Ioo (-b) (-a)

private def inner : Set ℝ := pair 0.440 1.271 ∪ pair 1.559 2.240 ∪
  pair 2.508 3.189 ∪ pair 3.476 4.252

private theorem inner_open : IsOpen inner := by
  have h (a b : ℝ) : IsOpen (pair a b) := isOpen_Ioo.union isOpen_Ioo
  exact (((h _ _).union (h _ _)).union (h _ _)).union (h _ _)

private theorem inner_subset : inner ⊆ event := by
  have h (a b : ℝ) : pair a b ⊆ shells a b :=
    union_subset_union Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  exact union_subset_union (union_subset_union (union_subset_union
    (h _ _) (h _ _)) (h _ _)) (h _ _)

private theorem inner_mass : Target.law.real inner = Target.law.real event := by
  have h (a b : ℝ) : pair a b =ᶠ[ae (volume : Measure ℝ)] shells a b :=
    Ioo_ae_eq_Ioc.union Ioo_ae_eq_Ioc
  have he : inner =ᶠ[ae (volume : Measure ℝ)] event :=
    (((h _ _).union (h _ _)).union (h _ _)).union (h _ _)
  have ha : Target.law ≪ volume := withDensity_absolutelyContinuous _ _
  exact measureReal_congr (he.filter_mono ha.ae_le)

private def ramp (n : ℕ) (x : ℝ) := min (((n : ℝ)+1) * infDist x innerᶜ) 1

private theorem ramp_range (n : ℕ) (x : ℝ) :
    0 ≤ ramp n x ∧ ramp n x ≤ 1 := by
  have hx : 0 ≤ infDist x innerᶜ := infDist_nonneg
  exact ⟨le_min (by positivity) zero_le_one,min_le_right _ _⟩

private theorem ramp_lipschitz (n : ℕ) (x y : ℝ) :
    |ramp n x - ramp n y| ≤ ((n : ℝ)+1) * |x-y| := by
  unfold ramp
  refine (abs_inf_sub_inf_le_abs _ _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
    (lipschitz_infDist_pt innerᶜ).dist_le_mul x y

private theorem ramp_zero (n : ℕ) (x : ℝ) (hx : x ∉ inner) : ramp n x = 0 := by
  rw [ramp,infDist_zero_of_mem (show x ∈ innerᶜ from hx),mul_zero,min_eq_left zero_le_one]

private theorem pointwise (x : ℝ) :
    Tendsto (fun n => ramp n x) atTop (𝓝 (inner.indicator (1 : ℝ → ℝ) x)) := by
  by_cases hx : x ∈ inner
  · rw [indicator_of_mem hx,Pi.one_apply]
    have hn : innerᶜ.Nonempty := ⟨0,by norm_num [inner,pair]⟩
    have hp : 0 < infDist x innerᶜ :=
      (inner_open.isClosed_compl.not_mem_iff_infDist_pos hn).mp (not_not.mpr hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / infDist x innerᶜ))] with n hn'
    rw [ramp,min_eq_right]
    exact (div_le_iff₀ hp).mp (hn'.trans (le_add_of_nonneg_right zero_le_one))
  · simp only [indicator_of_not_mem hx,ramp_zero _ _ hx]
    exact tendsto_const_nhds

private theorem mean_limit :
    Tendsto (fun n => ∫ x, ramp n x ∂Target.law) atTop (𝓝 (Target.law.real event)) := by
  rw [← inner_mass, ← integral_indicator_one inner_open.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_
    (integrable_const _) ?_ (ae_of_all _ pointwise)
  · intro n
    have hl : LipschitzWith ⟨(n:ℝ)+1,by positivity⟩ (ramp n) := by
      rw [lipschitzWith_iff_dist_le_mul]
      simpa only [Real.dist_eq] using ramp_lipschitz n
    exact hl.continuous.aestronglyMeasurable
  · intro n
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ramp_range n x).1]
      exact (ramp_range n x).2)

/-- The loss in target probability can be made arbitrarily small while
retaining pointwise domination by the indicator of the witness event. -/
theorem exists_test {ε : ℝ} (heps : 0 < ε) :
    ∃ (g : ℝ → ℝ) (L : ℝ), 0 < L ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
    (∀ x y, |g x - g y| ≤ L * |x - y|) ∧
    (∀ x, x ∉ GP.Variation.event → g x = 0) ∧
    GP.Target.law.real GP.Variation.event - ε ≤ ∫ z, g z ∂GP.Target.law := by
  obtain ⟨n,hn⟩ := (mean_limit.eventually
    (lt_mem_nhds (sub_lt_self _ heps))).exists
  exact ⟨ramp n,(n:ℝ)+1,by positivity,ramp_range n,ramp_lipschitz n,
    fun x hx => ramp_zero n x (fun h => hx (inner_subset h)),hn.le⟩

end GP.EventApprox
