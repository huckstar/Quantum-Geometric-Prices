import GeometricPriceLean.IQPFlowerBase
import GeometricPriceLean.IQPEventApprox
import GeometricPriceLean.IQPQuarter
import GeometricPriceLean.IQPVariance
import GeometricPriceLean.IQPVarianceLimit
import GeometricPriceLean.IQPSunflower
import GeometricPriceLean.IQPPetals

/-!
# A cubic-in-loglog upper bound on guaranteed omissions at one percent

This proof uses the uniform sunflower lemma instead of extracting the
sharp obstruction in the manuscript. It gives the power of loglog in
the converse. The leading constant and achievability require more work.
-/
noncomputable section
namespace GP.Flower
open GP.Cubic GP.Paths GP.Adaptive GP.FiberRows GP.ListRate GP.ListTest Filter Module Finset
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
variable {m : ℕ}

/-- The subspace can depend on every answer and the seed. -/
theorem cover (hk : 2 ≤ k m) (t : Strategy Bit (Tape m) (Site m))
    (ht : Greedy.Coordinates t)
    (hr : ∀ X, (Greedy.seen t X).card + budget m ≤ m.choose 3) :
    Lower.Covers (shifts V) t := by
  intro X
  have h : 6 * k m ^ 3 ≤ (univ \ Greedy.seen t X).card := by
    have hc := card_sdiff_add_card_eq_card (subset_univ (Greedy.seen t X))
    rw [card_univ, triple_card] at hc
    have hx := hr X
    unfold budget at hx
    omega
  obtain ⟨T,hts,htk,hf⟩ := Sunflower.extract _ (k m) hk h
  let i : Family m := ⟨T,htk,hf⟩
  exact ⟨i,fun d hd => Greedy.coordinate_le t ht X T hts ((mem_shifts V i d).mp hd)⟩

theorem large_variance {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ k m ∧ admissible 400 (V (m:=m)) ∧
      ∀ i : Family m, 1/4 - δ ≤ 1 - p (V i) none := by
  filter_upwards [B_eventually hδ, matching_rates] with m hm hs
  obtain ⟨_,hb,_,hD,hcount,_⟩ := hs
  have hmasses (T : Family m) :
      (∀ i, p (V T) (some i) ≤ B m) ∧ p (V T) none ≤ 3/4 + B m := by
    obtain ⟨R,hr,hsu,hd⟩ := T.property.2
    have hx := petal_bound T.val R hr hsu hd
    rw [T.property.1] at hx
    exact ⟨fun i => (hx.1 i).trans hb,hx.2.trans (add_le_add le_rfl hb)⟩
  refine ⟨hm.1,⟨count_families.trans hcount, fun T => ⟨⟨T.val.biUnion Subtype.val,
      coordinate_support _, ?_⟩,(hmasses T).1⟩⟩,?_⟩
  · have hz := coordinate_size T.val
    rw [T.property.1] at hz
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hz).trans hD
  · intro i
    linarith only [hm.2,(hmasses i).2]

/-- A bounded Lipschitz test separating the ideal law from every shift
with variance at least 1/4 - δ. Both the shift and the variance can vary. -/
theorem test {ε : ℝ} (he : 0 < ε) :
    ∃ (g : ℝ → ℝ) (L R δ : ℝ), 0 < L ∧ 0 ≤ R ∧ 0 < δ ∧
    (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x y, |g x-g y| ≤ L*|x-y|) ∧
    (∀ v, 1/4 - δ ≤ v → ∀ c, Pisier.K v g c ≤ R) ∧
    0.01302 - ε ≤ (∫ z, g z * z^2 ∂gaussianReal 0 1) - R := by
  have hε : 0 < ε/2 := by positivity
  obtain ⟨g,L,hL,hr,hl,hs,ht⟩ := EventApprox.exists_test hε
  have hLip : LipschitzWith ⟨L,hL.le⟩ g := by
    refine lipschitzWith_iff_dist_le_mul.mpr ?_
    simpa only [Real.dist_eq] using hl
  let A := Target.law.real Variation.event - 0.01302
  have hu : ∀ c, Pisier.K (1/4) g c ≤ A := Quarter.shift hLip.continuous.measurable hr hs
  have hA : 0 ≤ A := le_trans (by
    unfold Pisier.K
    exact integral_nonneg fun x => (hr _).1) (hu 0)
  obtain ⟨δ,hδ,hd⟩ := Spread.near hL hr hl hε
  refine ⟨g,L,A+ε/2,δ,hL,add_nonneg hA hε.le,hδ,hr,hl,?_,?_⟩
  · intro v hv c
    rcases le_total (1/4) v with h | h
    · exact (Spread.extend hLip.continuous hr hu h c).trans (le_add_of_nonneg_right hε.le)
    · exact (hd v hv h c).trans (add_le_add (hu c) le_rfl)
  · rw [weighted]
    unfold A
    linarith only [ht]

/-- Every finite randomized adaptive coordinate sampler leaving at least
6 ceil(6h)^3 bits unread on every path has mean TV at least 0.01302-o(1).
Seed averaging takes place before TV. -/
theorem adaptive_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (Ω : Type) [Fintype Ω]
    (μ : Ω → ℝ), (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Greedy.Coordinates (t r)) →
    (∀ r X, (Greedy.seen (t r) X).card + budget m ≤ m.choose 3) →
    0.01302 - ε ≤ 𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) := by
  have hε : 0 < ε/2 := by positivity
  obtain ⟨g,L,R,δ,hL,hR,hδ,hr,hl,hv,htest⟩ := test hε
  filter_upwards [large_variance hδ, ListTest.adaptive 400 hε hL hr hl] with m hm ho
  intro a Ω _ μ hp hn t ht hbudget
  have hx := ho a _ V hm.2.1 R hR (fun i => hv _ (hm.2.2 i)) Ω μ hp hn t
    (fun r => cover hm.1 (t r) (ht r) (hbudget r))
  exact le_trans (by linarith only [htest]) hx

/-- At one percent mean TV, some *positive probability* run reads more
than the indicated number of distinct coordinates. Repeated queries
count just once. This is a worst-case conclusion. -/
theorem one_percent :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (Ω : Type) [Fintype Ω]
    (μ : Ω → ℝ), (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Greedy.Coordinates (t r)) →
    (𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X)) ≤ 1/100 →
    ∃ r X, 0 < μ r ∧ m.choose 3 < (Greedy.seen (t r) X).card + budget m := by
  filter_upwards [adaptive_lower (show (0:ℝ) < 0.001 by norm_num)] with m hl
  intro a Ω _ μ hp hn t ht he
  by_contra! hall
  obtain ⟨s,hs⟩ : ∃ s, 0 < μ s := by
    by_contra! hnpos
    have hz : ∀ r, μ r = 0 := fun r => le_antisymm (hnpos r) (hp r)
    simp [hz] at hn
  let f := fun r => if 0 < μ r then r else s
  have hf (r) : 0 < μ (f r) := by unfold f; split <;> assumption
  let t' := fun r => t (f r)
  have hsame : Lower.law μ t' = Lower.law μ t := by
    funext X y
    unfold Lower.law
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : 0 < μ r
    · simp [t',f,hr]
    · simp [le_antisymm (not_lt.mp hr) (hp r)]
  have hr (r X) : (Greedy.seen (t' r) X).card + budget m ≤ m.choose 3 := by
    exact hall (f r) X (hf r)
  have hx := hl a Ω μ hp hn t' (fun r => ht (f r)) hr
  rw [hsame] at hx
  linarith only [hx,he]

end GP.Flower
