import GeometricPriceLean.IQPUpperRate
import GeometricPriceLean.IQPForcedResult

/-!
# Sharp converse for the first IQP transition

Each adaptive path selects its own low-support family from the common
list. The separation margin applies after averaging the random seed.
-/
noncomputable section
namespace GP.Upper
open GP.Cubic GP.Paths GP.FiberRows GP.Adaptive GP.ListTest GP.ListRate
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

variable {m k b : ℕ} {δ : ℝ}

def good (δ : ℝ) (b : ℕ) (T : Finset (Triple m)) : Prop :=
  1/4 - δ ≤ ∑ j : Option (Index (coordinate T)),
      if p (coordinate T) j ≤ 1/(2:ℝ)^b then p (coordinate T) j else 0

abbrev Family (m k b : ℕ) (δ : ℝ) := {T : Reach m k // good δ b T.val}

def V (T : Family m k b δ) := coordinate T.val.val

theorem family_count :
    Fintype.card (Family m k b δ) ≤ Fintype.card (Reach m k) :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem cover (t : Strategy Bit (Tape m) (Site m)) (ht : Greedy.Coordinates t) (X : Tape m)
    (h : ∃ T ⊆ univ \ Greedy.seen t X, (T.biUnion Subtype.val).card ≤ k ∧ good δ b T) :
    ∃ i : Family m k b δ, ∀ d ∈ shifts V i, d ∈ (t.space X).dualCoannihilator := by
  obtain ⟨T,hT,hk,hg⟩ := h
  let i : Family m k b δ := ⟨⟨T,hk⟩,hg⟩
  exact ⟨i,fun d hd => Greedy.coordinate_le t ht X T hT ((mem_shifts V i d).mp hd)⟩

/-- Uniform lower bound at an arbitrary fixed tolerance below the
cutoff certified by any family of Lipschitz tests. The omitted block has the full log-log correction. -/
theorem general {D : ℝ}
    (htest : ∀ {ε : ℝ}, 0 < ε →
      ∃ (g : ℝ → ℝ) (L R δ : ℝ), 0 < L ∧ 0 ≤ R ∧ 0 < δ ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x y, |g x-g y| ≤ L*|x-y|) ∧
      (∀ v, 1/4 - δ ≤ v → ∀ c, Pisier.K v g c ≤ R) ∧
      D - ε ≤ (∫ z, g z * z^2 ∂gaussianReal 0 1) - R)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop,
    ∀ (a : Site m → Bit) (Ω : Type) [Fintype Ω] (μ : Ω → ℝ),
    (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Greedy.Coordinates (t r)) →
    (∀ r X, (Greedy.seen (t r) X).card + Threshold.upper (Threshold.h m) C ≤ m.choose 3) →
    D - ε ≤ 𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) := by
  obtain ⟨δ,hδ,hana⟩ := Design.parameterized htest he
  obtain ⟨K,D,_,hsmall⟩ := Forced.small hδ
  obtain ⟨c,hc,ha⟩ := hana (scale K) (by unfold scale; positivity)
  refine ⟨c + 6*D + 3,by positivity,?_⟩
  intro C hC
  filter_upwards [ha, (width_tendsto hc).eventually hsmall, absorb_width hc hC,
    list_rate hc K] with m htest hselect hbudget hrate
  intro a Ω _ μ hp hn t ht hq
  let b := width c m
  let I := Family m (K*b) b δ
  have hcount : (Fintype.card I : ℝ) ≤ Real.exp (scale K * h m * Real.log m) :=
    (Nat.cast_le.mpr (family_count (m:=m) (k:=K*b) (b:=b) (δ:=δ))).trans hrate.2
  have hs (i : I) : ∃ A, Supported (V i) A ∧ (A.card:ℝ) ≤ scale K * h m :=
    ⟨i.val.val.biUnion Subtype.val,coordinate_support _,(Nat.cast_le.mpr i.val.property).trans hrate.1⟩
  have hcov : ∀ r, Lower.Covers (shifts (V : I → Space m)) (t r) := by
    intro r X
    have hnum : b.choose 3 + D*b^2 ≤ (univ \ Greedy.seen (t r) X).card := by
      have hc' := card_sdiff_add_card_eq_card (subset_univ (Greedy.seen (t r) X))
      rw [card_univ, triple_card] at hc'
      have hq' := hq r X
      exact hbudget.trans (by omega)
    exact cover (k:=K*b) (b:=b) (δ:=δ) (t r) (ht r) X (hselect m _ hnum)
  exact htest b (Nat.le_ceil _) a I V hcount hs (fun i => i.property) Ω μ hp hn t hcov

theorem converse {ε : ℝ} (he : 0 < ε) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop,
    ∀ (a : Site m → Bit) (Ω : Type) [Fintype Ω] (μ : Ω → ℝ),
    (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Greedy.Coordinates (t r)) →
    (∀ r X, (Greedy.seen (t r) X).card + Threshold.upper (Threshold.h m) C ≤ m.choose 3) →
    0.01302 - ε ≤ 𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) :=
  general Flower.test he

/-- A fixed 0.001 gap above one percent. -/
theorem bad :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop,
    ∀ (a : Site m → Bit) (Ω : Type) [Fintype Ω] (μ : Ω → ℝ),
    (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Greedy.Coordinates (t r)) →
    (∀ r X, (Greedy.seen (t r) X).card + Threshold.upper (Threshold.h m) C ≤ m.choose 3) →
    0.011 ≤ 𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) := by
  simpa only [show (0.01302:ℝ)-0.00202 = 0.011 by norm_num] using
    converse (show (0:ℝ)<0.00202 by norm_num)

end GP.Upper
