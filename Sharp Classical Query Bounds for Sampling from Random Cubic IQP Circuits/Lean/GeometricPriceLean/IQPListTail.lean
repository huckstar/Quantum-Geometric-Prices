import GeometricPriceLean.IQPDesmooth
import GeometricPriceLean.IQPOrthoLaw
import GeometricPriceLean.IQPCharacterConcentration

/-! Finite transfer of the Gaussian concentration estimate to the joint
law of normalized cubic fiber sums. The zero coefficient is included
in the same orthonormal family as all nonconstant characters. -/

noncomputable section
namespace GP.ListTest
open GP.Pisier GP.Cubic GP.Moments GP.Paths MeasureTheory Real Finset Module
open scoped BigOperators Classical

def cost (u B L η : ℝ) :=
  2 * exp (-(2*((η/2)/2)^2)/(Real.pi^2*(B*L^2))) + exp (-u)

theorem one_tail {m : ℕ} {ι U : Type} [Fintype ι] [DecidableEq ι] [Fintype U]
    [AddCommGroup U] [Module Bit U]
    {u B L η : ℝ} (hu : 64 ≤ u) (hm : u^100 = (m:ℝ))
    (hd : (Fintype.card (Option ι):ℝ) ≤ u)
    (hs : 4 * (2 * L * Fintype.card (Option ι)) / √u ≤ η/2)
    (b : Option ι → Site m → ℝ)
    (ho : ∀ i j, ∑ x, b i x * b j x = if i = j then 1 else 0)
    (hb : ∀ i x, |b i x| ≤ flatBound m (u^10))
    {ξ : ι → Dual Bit U} (hi : Function.Injective ξ)
    {p : ι → ℝ} {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hB : 0 < B) (hmax : ∀ i, p i ≤ B)
    {f : ℝ → ℝ} (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * |x-y|)
    (hbound : ∀ x, |f x| ≤ 1) (hη : 0 < η) :
    (𝔼 X, if η ≤ |discrepancy ξ p q f (fun i => sumPhase (b i) X)| then (1:ℝ) else 0)
      ≤ cost u B L η := by
  let F := discrepancy ξ p q f
  let A := 2 * L * Fintype.card (Option ι)
  have hA : 0 ≤ A := by unfold A; positivity
  have hlip : ∀ x y, |F x - F y| ≤ A * ‖x-y‖ :=
    discrepancy_sup ξ hq hq1 hp hp1 hL hf hbound
  have hc : LipschitzWith ⟨A,hA⟩ F := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hlip
  have hn (i : Option ι) : ∑ x, b i x^2 = 1 := by simpa [sq] using ho i i
  have h := Comparison.desmooth u hu hm hd b hn hb F hc.continuous.measurable A hA hlip (η/2)
  rw [Reference.law_of_orthonormal b ho] at h
  have hg := discrepancy_tail hi hp hB hmax hL hf hbound (half_pos hη) q
  have hh := h.trans (add_le_add hg le_rfl)
  rw [PhaseLaw.mass b _ (measurableSet_le measurable_const hc.continuous.measurable.abs)] at hh
  refine le_trans ?_ hh
  apply Finset.expect_le_expect
  intro X _
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  change (if η ≤ |F (fun i => sumPhase (b i) X)| then (1:ℝ) else 0) ≤ _
  split
  · rename_i hx
    rw [if_pos ((show η / 2 + 4 * A / √u ≤ η by unfold A; linarith only [hs]).trans hx)]
  · split <;> norm_num

/-- A union bound for a fixed list of checks. A sampler may choose an
index adaptively, without imposing any independence between checks. -/
theorem list_miss {I Ω : Type} [Fintype I] [Fintype Ω] (ok : I → Ω → Prop)
    {r : ℝ} (h : ∀ i, (𝔼 x, if ok i x then (0:ℝ) else 1) ≤ r) :
    (𝔼 x, if ∀ i, ok i x then (0:ℝ) else 1) ≤ (Fintype.card I:ℝ) * r := by
  calc
    _ ≤ 𝔼 x, ∑ i, if ok i x then (0:ℝ) else 1 := by
      apply expect_le_expect
      intro x _
      have hn (i : I) (_ : i ∈ univ) : 0 ≤ if ok i x then (0:ℝ) else 1 := by split <;> norm_num
      split
      · exact sum_nonneg hn
      · rename_i hbad
        obtain ⟨i,hi⟩ := not_forall.mp hbad
        simpa only [if_neg hi] using single_le_sum hn (mem_univ i)
    _ ≤ _ := by
      rw [expect_sum_comm]
      simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun i _ => h i)

end GP.ListTest
