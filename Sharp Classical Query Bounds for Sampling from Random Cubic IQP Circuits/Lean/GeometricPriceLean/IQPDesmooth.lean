import GeometricPriceLean.IQPBands

/-! Transfer of a Lipschitz discrepancy event from the unsmoothed
Gaussian reference to a cubic phase law. Only the coordinate maximum of
the smoothing noise is needed. -/

noncomputable section
namespace GP.Comparison
open MeasureTheory GP.Smoothing GP.Cubic GP.Moments GP.Bands Real Set
open scoped NNReal

variable {m : ℕ} {ι : Type} [Fintype ι]

theorem discrepancy_transfer (μ ν : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (v : ι → ℝ≥0) (hv : ∀ i, 0 < v i)
    (F : (ι → ℝ) → ℝ) (hF : Measurable F) (η δ r ε : ℝ) (hε : 0 ≤ ε)
    (ht : ∀ z : ι → ℝ, (∫ a in {a | a - z ∈ outside r}, kernel v z a) ≤ ε)
    (hf : ∀ x y, (∀ i, |y i - x i| ≤ r) → |F x - F y| ≤ δ) :
    μ.real {z | η+2*δ ≤ |F z|} ≤ ν.real {z | η ≤ |F z|} +
      (∫ a, |density μ v a - density ν v a|) + 2 * ε := by
  have hm (s : ℝ) : MeasurableSet {z | s ≤ |F z|} :=
    measurableSet_le measurable_const hF.abs
  have hd (x y : ι → ℝ) (h : y - x ∉ outside r) : |F x - F y| ≤ δ :=
    hf x y (fun i => le_of_not_gt (fun hi => h (mem_iUnion_of_mem i hi)))
  have h1 := expanded μ v hv (hm (η+2*δ)) (hm (η+δ))
    hε ht (fun z hz a ha => by
      change η+2*δ ≤ |F z| at hz
      change η+δ ≤ |F a|
      linarith only [hz, hd _ _ ha, abs_sub_abs_le_abs_sub (F z) (F a)])
  have h2 := expanded ν v hv (hm η).compl (hm (η+δ)).compl
    hε ht (fun z hz a ha => by
      change ¬ η ≤ |F z| at hz
      change ¬ η+δ ≤ |F a|
      rw [not_le] at hz ⊢
      have hh := hd _ _ ha
      rw [abs_sub_comm] at hh
      linarith only [hz, hh, abs_sub_abs_le_abs_sub (F a) (F z)])
  rw [measureReal_compl (hm _), measureReal_univ_eq_one] at h2
  have heq := integral_add_compl (hm (η+δ)) (density_integrable ν v hv)
  rw [density_mass ν v hv] at heq
  have h3 := (abs_le.mp (smoothed_diff μ ν v hv {z | η+δ ≤ |F z|})).2
  linarith only [h1,h2,h3,heq]

theorem discrepancy_cost (u D : ℝ) (hu : 64 ≤ u) (hd : D ≤ u) :
    2 * exp (-(u^6)) + 4 * D * exp (-2*u) ≤ exp (-u) := by
  have hp : 1 ≤ u := by linarith only [hu]
  have he : 2 + 4*D ≤ exp u := by
    have hs := Real.add_one_le_exp (u/2)
    have heq : exp u = exp (u/2)^2 := by rw [sq,← Real.exp_add,add_halves]
    rw [heq]
    nlinarith only [hd,hu,mul_le_mul_of_nonneg_right hu (show 0 ≤ u by linarith),
      pow_le_pow_left₀ (show 0 ≤ u/2+1 by linarith) hs 2]
  have hb : -u^6 ≤ -2*u := by
    have ht : u^2 ≤ u^6 := pow_le_pow_right₀ hp (by decide : 2 ≤ (6:ℕ))
    nlinarith only [ht,hu,mul_le_mul_of_nonneg_right hu (show 0 ≤ u by linarith)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) zero_le_two) le_rfl).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [← exp_add, show u + -2*u = -u by ring]


/-- A two-step enlargement by 2/√u in the sup norm covers the noise
on both sides. The total exceptional probability is bounded by exp(−u),
with no independence assumption on the input rows. -/
theorem desmooth (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m)
    (hd : (Fintype.card ι:ℝ) ≤ u) (b : ι → Site m → ℝ)
    (hn : ∀ i, ∑ x, b i x ^ 2 = 1)
    (hb : ∀ i x, |b i x| ≤ flatBound m (u^10))
    (F : (ι → ℝ) → ℝ) (hF : Measurable F) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x y, |F x - F y| ≤ K * ‖x-y‖) (η : ℝ) :
    (PhaseLaw.law b).real {z | η + 4*K/Real.sqrt u ≤ |F z|} ≤
      (Reference.law b).real {z | η ≤ |F z|} + Real.exp (-u) := by
  have h0 : 0 < u := by linarith only [hu]
  let v : ι → ℝ≥0 := fun _ => noise u
  have hv (i : ι) : 0 < v i := show (0:ℝ) < 1/u^2 by positivity
  let r := 2/Real.sqrt u
  let ε := Fintype.card ι * (2 * Real.exp (-2*u))
  have hr : 0 ≤ r := by unfold r; positivity
  have he : 0 ≤ ε := by unfold ε; positivity
  have heq (i : ι) : -(v i : ℝ)⁻¹ * r^2 / 2 = -2*u := by
    change -(1/u^2)⁻¹ * (2/Real.sqrt u)^2 / 2 = _
    rw [div_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  have ht (z : ι → ℝ) : (∫ a in {a | a - z ∈ outside r}, kernel v z a) ≤ ε := by
    apply (shift_tail v hv hr z).trans_eq
    simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ε]
  have hstep (x y : ι → ℝ) (hxy : ∀ i, |y i-x i| ≤ r) : |F x - F y| ≤ K*r := by
    refine (hf x y).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [norm_sub_rev]
    exact (pi_norm_le_iff_of_nonneg hr).mpr (fun i => by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using hxy i)
  rw [show 4*K/Real.sqrt u = 2*(K*r) by unfold r; ring]
  refine (discrepancy_transfer (PhaseLaw.law b) (Reference.law b) v hv F hF η _ _ _ he ht hstep).trans ?_
  have hh := smoothed u hu hm hd b hn hb
  unfold smoothTV at hh
  dsimp only [v,ε]
  linarith only [hh,discrepancy_cost u _ hu hd]

end GP.Comparison

