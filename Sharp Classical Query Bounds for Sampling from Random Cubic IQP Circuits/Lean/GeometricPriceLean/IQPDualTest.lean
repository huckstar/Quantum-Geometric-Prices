import GeometricPriceLean.IQPDualObjective
import GeometricPriceLean.IQPVariance
import GeometricPriceLean.IQPVarianceLimit

/-!
# A Lipschitz witness at any strict tolerance below Δ(1/4)

The quadratic penalty in the scalar variational formula is integrated
against Lebesgue measure. Its error is bounded by the integral of min(p,a).
Near optimality along the segment toward each individual Gaussian gives
one test against every possible shift. This avoids any assumption that the
optimal mixing distribution exists or can be computed.
-/
noncomputable section
namespace GP.DualTest
open MeasureTheory ProbabilityTheory

theorem near_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ f, Class f ∧ ∀ z, Class z → objective a f ≤ objective a z + b := by
  let S := objective a '' {f | Class f}
  have hn : S.Nonempty := ⟨_,q 0,q_class _,rfl⟩
  have hl : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,_,rfl⟩
    exact objective_nonneg ha f
  obtain ⟨_,⟨f,hf,rfl⟩,hx⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) hb)
  exact ⟨f,hf,fun z hz => hx.le.trans (add_le_add (csInf_le hl ⟨z,hz,rfl⟩) le_rfl)⟩

theorem separation {ε : ℝ} (he : 0 < ε) :
    ∃ (g : ℝ → ℝ) (L : ℝ), 0 < L ∧
    (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x y, |g x-g y| ≤ L*|x-y|) ∧
    ∀ c, Variation.deltaQuarter Target.law - ε ≤
      (∫ z, g z * z^2 ∂gaussianReal 0 1) - Pisier.K (1/4) g c := by
  obtain ⟨a,ha,hcap⟩ := cap_limit (half_pos he)
  let t := min 1 (a*ε/40)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ a*ε/40 := min_le_right _ _
  obtain ⟨f,hf,hmin⟩ := near_min ha (show 0 < t * (ε/4) by positivity)
  obtain ⟨L,hL,hl⟩ := grad_lip ha hf.1
  refine ⟨grad a f,L,hL,fun x => range a _,hl,?_⟩
  intro c
  have hq := mix_class hf c ht.le ht1
  have hdiff := derivative_bound ha hf.1 (good_q c) t hq.1
  have hsmall : 5*t^2/a*(1+1) ≤ t*(ε/4) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left ht2 ht.le]
  have hgrad : (∫ x, grad a f x * q c x) - (∫ x, grad a f x * f x) ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hmin _ hq,hdiff,hsmall]
  rw [← p_eq,← q_eq _ (grad_cont a hf.1)]
  linarith only [hgrad,objective_lower ha hf,hcap,objective_le ha hf.1]

theorem test {ε : ℝ} (he : 0 < ε) :
    ∃ (g : ℝ → ℝ) (L R δ : ℝ), 0 < L ∧ 0 ≤ R ∧ 0 < δ ∧
    (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x y, |g x-g y| ≤ L*|x-y|) ∧
    (∀ v, 1/4 - δ ≤ v → ∀ c, Pisier.K v g c ≤ R) ∧
    Variation.deltaQuarter Target.law - ε ≤ (∫ z, g z * z^2 ∂gaussianReal 0 1) - R := by
  have hε := half_pos he
  obtain ⟨g,L,hL,hr,hl,ht⟩ := separation hε
  have hLip : LipschitzWith ⟨L,hL.le⟩ g := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    simpa only [Real.dist_eq] using hl
  let A := (∫ z, g z * z^2 ∂gaussianReal 0 1) - (Variation.deltaQuarter Target.law - ε/2)
  have hu : ∀ c, Pisier.K (1/4) g c ≤ A := fun c => by unfold A; linarith only [ht c]
  have hA : 0 ≤ A := le_trans (by
    unfold Pisier.K
    exact integral_nonneg fun x => (hr _).1) (hu 0)
  obtain ⟨δ,hδ,hd⟩ := Spread.near hL hr hl hε
  refine ⟨g,L,A+ε/2,δ,hL,add_nonneg hA hε.le,hδ,hr,hl,?_,?_⟩
  · intro v hv c
    rcases le_total (1/4) v with h | h
    · exact (Spread.extend hLip.continuous hr hu h c).trans (le_add_of_nonneg_right hε.le)
    · exact (hd v hv h c).trans (add_le_add (hu c) le_rfl)
  · unfold A
    linarith only

end GP.DualTest
