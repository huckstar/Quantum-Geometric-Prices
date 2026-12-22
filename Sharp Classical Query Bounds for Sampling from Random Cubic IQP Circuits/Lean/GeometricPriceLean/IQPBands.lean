import GeometricPriceLean.IQPPair
import GeometricPriceLean.IQPComparison
import GeometricPriceLean.IQPBoundary
import GeometricPriceLean.IQPShiftTail

/-! Removing smoothing for simultaneous two-sided threshold events.
A separate Gaussian tail controls each perturbation. Only the reference
law needs a boundary estimate. -/

namespace GP.Bands
open MeasureTheory ProbabilityTheory GP.Smoothing GP.Comparison GP.Cubic Set
open scoped NNReal BigOperators
noncomputable section

variable {ι : Type} [Fintype ι] {m : ℕ}
variable (μ ν : Measure (ι → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)


include hv in
/-- An event expands under smoothing by at most the Gaussian tail. -/
theorem expanded {A C : Set (ι → ℝ)} (hA : MeasurableSet A) (hC : MeasurableSet C)
    {r ε : ℝ} (he : 0 ≤ ε)
    (ht : ∀ z : ι → ℝ, (∫ a in {a | a - z ∈ outside r}, kernel v z a) ≤ ε)
    (hs : ∀ z ∈ A, ∀ a, a - z ∉ outside r → a ∈ C) :
    μ.real A ≤ (∫ a in C, density μ v a) + ε := by
  have hj : Integrable (Function.uncurry (kernel v)) (μ.prod (volume.restrict C)) := by
    have hh := (joint_integrability μ v hv).restrict (s := (Set.univ ×ˢ C))
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hh
    exact hh
  change μ.real A ≤ (∫ a in C, ∫ z, kernel v z a ∂μ) + ε
  rw [← integral_integral_swap hj, ← integral_indicator_one hA]
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hA
  have hc := integrable_const (μ := μ) ε
  have hpoint (z : ι → ℝ) : A.indicator (fun _ => (1:ℝ)) z ≤ (∫ a in C, kernel v z a) + ε := by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      have hsub : Cᶜ ⊆ {a | a - z ∈ outside r} := by
        intro a ha
        exact by_contradiction (fun h => ha (hs z hz a h))
      have hle := (setIntegral_mono_set (kernel_integrable v z).integrableOn
        (ae_of_all _ (kernel_nonneg v z)) (ae_of_all _ (fun a => @hsub a))).trans (ht z)
      have hm := integral_add_compl hC (kernel_integrable v z)
      rw [kernel_mass v hv] at hm
      exact hm.symm.trans_le (add_le_add le_rfl hle)
    · rw [indicator_of_not_mem hz]
      exact add_nonneg (integral_nonneg (kernel_nonneg v z)) he
  refine (integral_mono hi (hj.integral_prod_left.add hc) hpoint).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hj.integral_prod_left hc, integral_const, measureReal_univ_eq_one, one_smul]
  rfl

include hv in
theorem smoothed_diff (C : Set (ι → ℝ)) :
    |(∫ a in C, density μ v a) - (∫ a in C, density ν v a)| ≤
      ∫ a, |density μ v a - density ν v a| := by
  have hi := density_integrable μ v hv
  have hj := density_integrable ν v hv
  rw [← integral_sub hi.restrict hj.restrict]
  exact abs_integral_le_integral_abs.trans (setIntegral_le_integral (hi.sub hj).abs
    (ae_of_all _ fun _ => abs_nonneg _))


omit [Fintype ι] in
theorem strip_step (S : Finset ι) (r δ : ℝ) {z a : ι → ℝ}
    (hz : z ∈ strip S r) (ha : a - z ∉ outside δ) : a ∈ strip S (r+δ) := by
  intro i hi
  have h : |a i - z i| ≤ δ := le_of_not_gt (fun h => ha (mem_iUnion_of_mem i h))
  linarith [abs_sub_abs_le_abs_sub (a i) (z i), hz i hi]

include hv in
theorem transfer (S : Finset ι) (r : ℝ) {δ ε : ℝ} (he : 0 ≤ ε)
    (ht : ∀ z : ι → ℝ, (∫ a in {a | a - z ∈ outside δ}, kernel v z a) ≤ ε) :
    μ.real (strip S r) ≤ ν.real (strip S (r+δ+δ)) +
      (∫ a, |density μ v a - density ν v a|) + 2 * ε := by
  have h1 := expanded μ v hv (strip_measurable S r) (strip_measurable S (r+δ))
    he ht (fun _ hz _ ha => strip_step S r δ hz ha)
  have h2 := expanded ν v hv (strip_measurable S (r+δ+δ)).compl
    (strip_measurable S (r+δ)).compl he ht (by
      intro z hz a ha h
      apply hz
      apply strip_step S (r+δ) δ h
      intro hh
      apply ha
      obtain ⟨i,hi⟩ := mem_iUnion.mp hh
      apply mem_iUnion_of_mem i
      change δ < |(a-z) i|
      rw [← neg_sub z a, Pi.neg_apply, abs_neg]
      exact hi)
  rw [measureReal_compl (strip_measurable _ _), measureReal_univ_eq_one] at h2
  have heq := integral_add_compl (strip_measurable S (r+δ)) (density_integrable ν v hv)
  rw [density_mass ν v hv] at heq
  have h3 := (abs_le.mp (smoothed_diff μ ν v hv (strip S (r+δ)))).2
  linarith only [h1,h2,h3,heq]


/-- Two expansions of width 1/√u remove independent noise of variance
1/u². Only the comparison law needs standard normal marginals. -/
theorem band_bound (hn : ∀ i, ν.map (fun z => z i) = gaussianReal 0 1)
    (u : ℝ) (hu : 64 ≤ u) (S : Finset ι) (r : ℝ) :
    |μ.real (strip S r) - ν.real (strip S r)| ≤
      (∫ a, |density μ (fun _ => noise u) a - density ν (fun _ => noise u) a|) +
      4 * Fintype.card ι * Real.exp (-u/2) + 4 * Fintype.card ι / Real.sqrt u := by
  have h0 : 0 < u := by linarith
  let w : ι → ℝ≥0 := fun _ => noise u
  have hw (i : ι) : 0 < w i := show (0:ℝ) < 1/u^2 by positivity
  let δ := 1 / Real.sqrt u
  let ε := Fintype.card ι * (2 * Real.exp (-u/2))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have he : 0 ≤ ε := by unfold ε; positivity
  have heq (i : ι) : -(w i : ℝ)⁻¹ * δ^2 / 2 = -u/2 := by
    change -(1/u^2)⁻¹ * (1/Real.sqrt u)^2 / 2 = _
    rw [div_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  have ht (z : ι → ℝ) : (∫ a in {a | a - z ∈ outside δ}, kernel w z a) ≤ ε := by
    apply (shift_tail w hw hδ z).trans_eq
    simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ε]
  have h1 := transfer μ ν w hw S r he ht
  have h2 := transfer ν μ w hw S (r-δ-δ) he ht
  rw [show r-δ-δ+δ+δ = r by ring] at h2
  simp_rw [abs_sub_comm (density ν w _) (density μ w _)] at h2
  have h3 := boundary ν hn S (show r ≤ r+δ+δ by linarith)
  have h4 := boundary ν hn S (show r-δ-δ ≤ r by linarith)
  rw [show 4 * (Fintype.card ι : ℝ) / Real.sqrt u = 4 * Fintype.card ι * δ by
    unfold δ; ring]
  unfold ε at h1 h2
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2,h3,h4]


/-- The joint band and a marginal determine the fixed-sketch statistic. -/
theorem centered_bound (μ ν : Measure (Fin 2 → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hn : ∀ i, ν.map (fun z => z i) = gaussianReal 0 1)
    (u : ℝ) (hu : 64 ≤ u) (p : ℝ) (hp : |p| ≤ 1) :
    |Pair.centered μ p - Pair.centered ν p| ≤
      3 * (∫ a, |density μ (fun _ => noise u) a - density ν (fun _ => noise u) a|) +
      24 * Real.exp (-u/2) + 24 / Real.sqrt u := by
  have h₁ := band_bound μ ν hn u hu Finset.univ 1
  have h₂ := band_bound μ ν hn u hu {0} 1
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h₁ h₂
  have hs (S : Finset (Fin 2)) : Pair.band S = strip S 1 := rfl
  have he : Pair.centered μ p - Pair.centered ν p =
      (μ.real (strip Finset.univ 1) - ν.real (strip Finset.univ 1)) -
      2*p*(μ.real (strip {0} 1) - ν.real (strip {0} 1)) := by
    simp only [Pair.centered, hs]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp zero_le_two)
    (abs_nonneg (μ.real (strip {0} 1) - ν.real (strip {0} 1)))
  rw [show (24:ℝ) / Real.sqrt u = 3 * (8 / Real.sqrt u) by ring]
  linarith only [h₁,h₂,h₃]


/-- Uniform quantitative comparison for a translated pair of one-layer
IQP circuits. The common Gaussian source may have singular projections. -/
theorem pair_bound (p : Site m → GP.Paths.Bit) (b : Tape m) (y : Site m)
    (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) (q : ℝ) (hq : |q| ≤ 1) :
    |Pair.centered (Pair.law p b y) q -
      Pair.centered (Reference.law (Pair.weights p b y)) q| ≤
      6 * Real.exp (-(u^6)) + 24 * Real.exp (-u/2) + 24 / Real.sqrt u := by
  rw [Pair.law_eq]
  have hd : (Fintype.card (Fin 2):ℝ) ≤ u := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have ht := smoothed u hu hm hd (Pair.weights p b y)
    (Pair.weights_norm p b y) (Pair.weights_bound p b y u)
  unfold smoothTV at ht
  refine (centered_bound _ _ (fun i =>
    Reference.marginal _ i (Pair.weights_norm p b y i)) u hu q hq).trans ?_
  linarith only [ht]

end
end GP.Bands
