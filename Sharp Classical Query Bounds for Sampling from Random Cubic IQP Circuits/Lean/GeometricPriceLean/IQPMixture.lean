import GeometricPriceLean.IQPMixtureGrid

/-!
# A finite mixture of Gaussian density ratios for the one-percent sampler

A truncated quadratic is smoothed, discretized on one common grid and
scaled to have Gaussian integral at most one. A final component absorbs
the unused probability. Pointwise lower approximation on a compact interval
suffices because both sampling laws have mass one.
-/
noncomputable section
namespace GP.Mixture
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

private theorem weight_bound {n : ℕ} {w c : Fin n → ℝ} {v : ℝ≥0}
    (hu : ∀ x : ℝ, ∑ i, w i * kernel (c i) v x ≤ x^2 + 2*(v:ℝ)) :
    ∑ i, w i * normFactor (c i) v ≤ 1 + 2*(v:ℝ) := by
  have hi (i : Fin n) (_ : i ∈ univ) :
      Integrable (fun z => w i * kernel (c i) v z) (gaussianReal 0 1) :=
    (kernel_integrable _ _).const_mul _
  have h := integral_mono (integrable_finset_sum _ hi)
    ((Gaussian.integrable_pow 1 2).add (integrable_const (2*(v:ℝ)))) hu
  erw [integral_finset_sum _ hi, integral_add (Gaussian.integrable_pow 1 2)
    (integrable_const (2*(v:ℝ))), Gaussian.moment] at h
  simp only [integral_const_mul] at h
  norm_num [Wick.gaussian] at h
  exact h

theorem approx {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ (n : ℕ) (w c : Fin n → ℝ) (v : ℝ≥0), 0 < v ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i) = 1 ∧ ∀ x : ℝ, |x| ≤ B → x^2 - ε ≤ ∑ i, w i * bump (c i) v x := by
  let A := B+1
  have hA : 0 < A := by unfold A; positivity
  let D := A^2 + 1 + 2*B^2
  have hD : 0 < D := by unfold D; positivity
  let v : ℝ≥0 := ⟨ε/D, by positivity⟩
  have hv' : (0:ℝ) < v := div_pos he hD
  have hv : 0 < v := NNReal.coe_pos.mp hv'
  have heq : D * (v:ℝ) = ε := mul_div_cancel₀ _ hD.ne'
  obtain ⟨n,w,c,hw,herr⟩ := positive_grid hv hA hv'
  let L := 1 + 2*(v:ℝ)
  have hL : 0 < L := by unfold L; positivity
  have hu (x : ℝ) : ∑ i, w i * kernel (c i) v x ≤ x^2 + 2*(v:ℝ) := by
    linarith only [upper hv hA x,(abs_le.mp (herr x)).2]
  let q := fun i => w i * normFactor (c i) v / L
  have hq (i) : 0 ≤ q i := div_nonneg (mul_nonneg (hw _) (normFactor_pos _ _).le) hL.le
  have hres : 0 ≤ 1 - ∑ i, q i := by
    rw [sub_nonneg]
    unfold q
    rw [← sum_div]
    exact div_le_one_of_le₀ (weight_bound hu) hL.le
  refine ⟨n+1, Fin.cons (1-∑ i, q i) q, Fin.cons 0 c, v, hv, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hres
    | succ j => simpa only [Fin.cons_succ] using hq j
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]
  intro x hx
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hres (bump_pos _ _ _).le))
  have ht (i : Fin n) :
      q i * bump (c i) v x = (w i * kernel (c i) v x) / L := by
    have h := (normFactor_pos (c i) v).ne'
    unfold bump q
    field_simp
    ring
  simp_rw [ht]
  rw [← sum_div, le_div_iff₀ hL]
  have hx' : |x| ≤ A-1 := by unfold A; linarith only [hx]
  have hs : x^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  unfold L
  unfold D at heq
  linarith only [mul_le_mul_of_nonneg_right hs hv'.le, heq, mul_pos he hv',
    (abs_le.mp (herr x)).1, lower hv hA hx']

end GP.Mixture
