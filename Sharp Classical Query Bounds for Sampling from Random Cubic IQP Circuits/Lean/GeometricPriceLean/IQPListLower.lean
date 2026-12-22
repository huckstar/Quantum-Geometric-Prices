import GeometricPriceLean.IQPListComparison
import GeometricPriceLean.IQPIdealTest

/-! From a list of subspaces to an adaptive lower bound.
All estimates under the true sampling law and all clipping losses are
discharged here. The remaining hypotheses specify which subspace fits each
leaf, the fiber sizes, and a scalar Gaussian shift test. -/

noncomputable section
namespace GP.ListTest
open GP.Cubic GP.Paths GP.FiberRows GP.Adaptive MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Classical
variable {m : ℕ} {I : Type} (V : I → Space m)

def shifts (i : I) : Finset (Tape m) := univ.map (Function.Embedding.subtype fun x => x ∈ V i)

theorem mem_shifts (i : I) (b : Tape m) : b ∈ shifts V i ↔ b ∈ V i := by
  simp [shifts]

theorem local_test (a : Site m → Bit) {f : ℝ → ℝ} {R η : ℝ}
    (hg : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hR : 0 ≤ R) (he : 0 ≤ η)
    (hc : ∀ i (c : ℝ), Pisier.K (1 - p (V i) none) f c ≤ R) :
    Lower.Comparison (fun X y => f (Single.amp a X y)) (ok a f η V)
      (shifts V) (R+η) := by
  refine ⟨fun _ _ => hg _, add_nonneg hR he, ?_, ?_, ?_⟩
  · intro i
    exact ⟨0, (mem_shifts V i 0).mpr (V i).zero_mem⟩
  · intro i X y d hd
    have h := invariant (f := f) a y (V i) X ⟨d,(mem_shifts V i d).mp hd⟩
    change gap a y (V i) f (X+d) = _ at h
    rw [ok,ok,h]
  · intro i X y ho
    have h := (abs_lt.mp ho).2
    unfold gap at h
    have hm : (𝔼 u : V i, f (Single.amp a (X+u.val) y)) ≤ R + η := by
      linarith only [h,hc i (center a y (V i) X)]
    rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at hm
    rw [shifts,sum_map,sum_const,card_map,card_univ,nsmul_eq_mul,mul_comm]
    exact hm

/-- The sampler is a finite distribution on adaptive decision trees.
The scalar test and its Lipschitz constant are fixed before taking m large.
The subspaces, public signs, branching rules and the seed law can vary. -/
theorem adaptive (C : ℝ) {ε L : ℝ} (he : 0 < ε) (hL : 0 < L)
    {f : ℝ → ℝ} (hg : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf : ∀ x y, |f x-f y| ≤ L*|x-y|) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (I : Type) [Fintype I] (V : I → Space m),
    admissible C V → ∀ R : ℝ, 0 ≤ R →
    (∀ i c, Pisier.K (1 - p (V i) none) f c ≤ R) →
    ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Lower.Covers (shifts V) (t r)) →
    (∫ z, f z*z^2 ∂gaussianReal 0 1) - R - ε ≤
      𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) := by
  have hb (x) : |f x| ≤ 1 := by rw [abs_of_nonneg (hg x).1]; exact (hg x).2
  have hq : 0 < ε/4 := by positivity
  filter_upwards [simultaneous C hq hL hf hb ((ε/4)^2) (by positivity),
    Ideal.test_convergence hL hg hf _ hq,
    Single.root_grows.eventually (eventually_ge_atTop 16)] with m h hi hs
  intro a J _ W ha R hR hc Ω _ μ hp hn t ht
  have hmiss : (𝔼 X, 𝔼 y, Lower.miss (ok a f (ε/4) W) X y) ≤ (ε/4)^2 := by
    rw [expect_comm]
    exact expect_le univ_nonempty fun y _ => h a J W ha y
  have hl := Lower.comparison_error a hs (local_test W a hg hR hq.le hc) μ hp hn t ht hmiss
  rw [Real.sqrt_sq hq.le] at hl
  exact le_trans (by linarith only [hi a]) hl

end GP.ListTest
