import GeometricPriceLean.IQPDesignTransfer
import GeometricPriceLean.IQPFlowerResult

/-!
# A sharp-scale adaptive converse from light fibers

All light fibers participate, including the zero fiber whenever it is
light. For each fixed accuracy we choose the tolerance on the total
light mass before the list complexity K is specified. Only the constant
added to H depends on the list complexity.
-/
noncomputable section
namespace GP.Design
open GP.Cubic GP.Paths GP.FiberRows GP.Adaptive GP.ListTest GP.ListRate
open GP.Comparison MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical BigOperators

theorem parameterized {D : ℝ}
    (htest : ∀ {ε : ℝ}, 0 < ε →
      ∃ (g : ℝ → ℝ) (L R δ : ℝ), 0 < L ∧ 0 ≤ R ∧ 0 < δ ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x y, |g x-g y| ≤ L*|x-y|) ∧
      (∀ v, 1/4 - δ ≤ v → ∀ c, Pisier.K v g c ≤ R) ∧
      D - ε ≤ (∫ z, g z * z^2 ∂gaussianReal 0 1) - R)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, Threshold.H m + C ≤ (b:ℝ) →
    ∀ (a : Site m → Bit) (I : Type) [Fintype I] (V : I → Space m),
    (Fintype.card I : ℝ) ≤ Real.exp (K * h m * Real.log m) →
    (∀ i, ∃ A, Supported (V i) A ∧ (A.card:ℝ) ≤ K * h m) →
    (∀ i, 1/4 - δ ≤ ∑ j : Option (Index (V i)),
      if p (V i) j ≤ 1/(2:ℝ)^b then p (V i) j else 0) →
    ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Lower.Covers (shifts V) (t r)) →
    D - ε ≤ 𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) := by
  let η := ε/5
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨g,L,R,δ,hL,hR,hδ,hr,hl,hv,htest⟩ := htest hη
  refine ⟨δ,hδ,?_⟩
  intro K hK
  obtain ⟨C,hc,hdec⟩ := decay_short hK hL hη (show 0 < η^2 by positivity)
  refine ⟨C,hc,?_⟩
  filter_upwards [size_grows.eventually (eventually_ge_atTop 64),D_le_size K,D_le_power K,
    smoothing K hη hL, hdec, h_grows.eventually (eventually_ge_atTop 1),
    Ideal.test_convergence hL hr hl _ hη, Single.root_grows.eventually (eventually_ge_atTop 16)]
    with m hu hd hp hs hcost hh hi h16
  intro b hb a I _ V hcount hsupport hmass Ω _ μ hμ hn t ht
  have hB : 0 < 1/(2:ℝ)^b := by positivity
  have hmiss : (𝔼 X, 𝔼 y, Lower.miss (passes a g (R+η) V) X y) ≤ η^2 := by
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro y _
    have ho (i : I) :
        (𝔼 X, if passes a g (R+η) V i X y then (0:ℝ) else 1) ≤
        cost (size m) (1/(2:ℝ)^b) L η := by
      obtain ⟨A,hA,hcard⟩ := hsupport i
      exact one a y (V i) hη hL hl hr hu hd hp hs hB
        ⟨A,hA,support_estimate hK hh hcard⟩ (hv _ (hmass i))
    have ht' := list_miss (fun i X => passes a g (R+η) V i X y) ho
    have hz := ht'.trans ((mul_le_mul_of_nonneg_right hcount
      (show 0 ≤ cost (size m) (1/(2:ℝ)^b) L η by unfold cost; positivity)).trans (hcost b hb))
    refine Eq.trans_le ?_ hz
    apply expect_congr rfl
    intro X _
    simp only [Lower.miss]
    split <;> rfl
  have hx := Lower.comparison_error a h16 (accepted a V (add_nonneg hR hη.le) hr)
    μ hμ hn t ht hmiss
  rw [Real.sqrt_sq hη.le] at hx
  exact le_trans (by unfold η at *; linarith only [htest,hi a]) hx

theorem analytic {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, Threshold.H m + C ≤ (b:ℝ) →
    ∀ (a : Site m → Bit) (I : Type) [Fintype I] (V : I → Space m),
    (Fintype.card I : ℝ) ≤ Real.exp (K * h m * Real.log m) →
    (∀ i, ∃ A, Supported (V i) A ∧ (A.card:ℝ) ≤ K * h m) →
    (∀ i, 1/4 - δ ≤ ∑ j : Option (Index (V i)),
      if p (V i) j ≤ 1/(2:ℝ)^b then p (V i) j else 0) →
    ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Lower.Covers (shifts V) (t r)) →
    0.01302 - ε ≤ 𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) :=
  parameterized Flower.test he

/-- Fixed numerical margin above 1% for the adaptive lower bound. -/
theorem sharp :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, Threshold.H m + C ≤ (b:ℝ) →
    ∀ (a : Site m → Bit) (I : Type) [Fintype I] (V : I → Space m),
    (Fintype.card I : ℝ) ≤ Real.exp (K * h m * Real.log m) →
    (∀ i, ∃ A, Supported (V i) A ∧ (A.card:ℝ) ≤ K * h m) →
    (∀ i, 1/4 - δ ≤ ∑ j : Option (Index (V i)),
      if p (V i) j ≤ 1/(2:ℝ)^b then p (V i) j else 0) →
    ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Lower.Covers (shifts V) (t r)) →
    0.011 ≤ 𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) := by
  simpa only [show (0.01302:ℝ) - 0.00202 = 0.011 by norm_num] using
    analytic (show (0:ℝ)<0.00202 by norm_num)

end GP.Design
