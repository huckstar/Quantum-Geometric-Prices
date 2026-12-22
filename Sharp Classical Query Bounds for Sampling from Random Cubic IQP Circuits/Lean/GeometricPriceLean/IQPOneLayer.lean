import GeometricPriceLean.IQPIdeal
import GeometricPriceLean.IQPBands
import GeometricPriceLean.IQPCollision
import GeometricPriceLean.IQPGatesBound
import GeometricPriceLean.IQPIndependent
import GeometricPriceLean.IQPCovarianceBound
import GeometricPriceLean.IQPComparison

/-!
# Common kernels for the one-layer cubic ensemble

The public sign table, randomized sampler, and kernel are all quantified after
a common dimension threshold. The target is the actual squared Walsh sum.
-/

noncomputable section
namespace GP.OneLayer
open Filter Real Finset Module MeasureTheory ProbabilityTheory GP.Cubic GP.Paths GP.Fixed
open scoped BigOperators

def τ := 2 * gaussianPDFReal 0 1 1
def K := Real.sqrt (3 * Independent.p / (1 - Independent.p))
def loss (m : ℕ) := Single.err m +
    (6 * Real.exp (-(Comparison.size m ^ 6)) + 24 * Real.exp (-Comparison.size m / 2)
      + 24 / Real.sqrt (Comparison.size m))
def slack (m : ℕ) := remainder Independent.p (loss m)

theorem loss_zero : Tendsto loss atTop (nhds 0) := by
  have ha := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp Comparison.size_grows))
  have hb := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr Comparison.size_grows))
  have hc := (tendsto_const_nhds (x := (24:ℝ))).div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp Comparison.size_grows)
  unfold loss
  simpa only [sqrt_eq_rpow, Function.comp_def, neg_div, mul_zero, add_zero] using
    Single.err_zero.add (((ha.const_mul 6).add (hb.const_mul 24)).add hc)

theorem slack_zero : Tendsto slack atTop (nhds 0) :=
  remainder_tendsto Independent.p loss_zero

theorem K_pos : 0 < K := Real.sqrt_pos.mpr
  (div_pos (mul_pos (by norm_num) Independent.p_pos) (sub_pos.mpr Independent.p_lt_one))

theorem fixed_lower :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (V : Submodule Bit (Tape m))
      (Q : Tape m → Site m → ℝ),
      (∀ x y, 0 ≤ Q x y) → (∀ x, ∑ y, Q x y = 1) →
      (∀ x b, b ∈ V → Q (x+b) = Q x) →
      τ - K * (7/8 : ℝ) ^ ((finrank Bit V : ℝ) / (2 * width m)) - slack m ≤
        𝔼 x, Cells.tv (Single.law a x) (Q x) := by
  classical
  filter_upwards [eventually_ge_atTop 3, Comparison.size_grows.eventually (eventually_ge_atTop 64),
    Single.root_grows.eventually (eventually_ge_atTop 16),
    loss_zero.eventually (gt_mem_nhds zero_lt_one)] with m hm hu hr he
  intro a V Q hQ nQ invQ
  letI : Fintype V := Fintype.ofFinite V
  have h100 : Comparison.size m ^ 100 = m := by
    rw [Comparison.size_power]
    norm_num
  have hl : 0 ≤ loss m := by unfold loss Single.err; positivity
  refine fixed_bound V (Single.law a) Q Independent.p_pos Independent.p_lt_one hl
    (le_of_lt he) (fun X => (Single.normalized a X).1) hQ
    (fun X => (Single.normalized a X).2) nQ invQ (fun b => Fibers.singleBias b.val)
    ?_ (Fibers.one_bias V hm) ?_ ?_
  · intro b
    rw [Pair.pair_score]
    apply Finset.expect_le univ_nonempty
    intro y _
    have hq : |Independent.p| ≤ 1 := by
      rw [abs_of_pos Independent.p_pos]
      exact Independent.p_lt_one.le
    have h1 := (abs_le.mp (Bands.pair_bound a b.val y _ hu h100 _ hq)).2
    have h2 : Pair.centered (Reference.law (Pair.weights a b.val y)) Independent.p ≤
        Independent.p * (1-Independent.p) * Fibers.singleBias b.val ^ 2 :=
      Covariance.gaussian_bound a b.val y
    have h3 : 0 ≤ Single.err m := (Real.exp_pos _).le
    unfold loss
    linarith only [h1,h2,h3]
  · exact (Single.fourth a hr).trans (add_le_add le_rfl
      (le_add_of_nonneg_right (by positivity)))
  · have hs : {x : ℝ | |x| ≤ 1} = Set.Icc (-1 : ℝ) 1 := by ext x; simp [abs_le]
    have hi := Ideal.estimate a _ hu h100
    rw [hs] at hi
    exact hi.trans (add_le_add le_rfl (le_add_of_nonneg_left (Real.exp_pos _).le))

/-- A fixed gap below the uniform-sampling limit forces a small kernel. -/
theorem dimension {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (V : Submodule Bit (Tape m))
      (Q : Tape m → Site m → ℝ),
      (∀ x y, 0 ≤ Q x y) → (∀ x, ∑ y, Q x y = 1) →
      (∀ x b, b ∈ V → Q (x+b) = Q x) →
      (𝔼 x, Cells.tv (Single.law a x) (Q x)) ≤ τ - γ →
      (finrank Bit V : ℝ) ≤ dimConstant γ K * (m:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 3, fixed_lower,
    slack_zero.eventually (gt_mem_nhds (show 0 < γ / 2 by positivity))] with m hm hl he
  intro a V Q hQ nQ invQ gain
  exact dimension_bound hm hγ K_pos (le_of_lt he) gain (hl a V Q hQ nQ invQ)

/-- In particular this holds for XOR/AND circuits with any finite seed law. -/
theorem gate_lower {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (s : ℕ)
      (C : Gates.Circuit (Tape m) (Gates.Word s) m 0) (μ : Gates.Word s → ℝ),
      (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
      (𝔼 x, Cells.tv (Single.law a x) (C.law μ x)) ≤ τ - γ →
      (m.choose 3 : ℝ) / 2 - (dimConstant γ K + 1) / 2 * (m:ℝ)^2 ≤ C.cost := by
  filter_upwards [eventually_ge_atTop 3, dimension hγ] with m hm hd
  intro a s C μ hp hn gain
  have hg := C.cost_of_kernel_bound μ (D := dimConstant γ K * (m:ℝ)^2)
    (fun V hv => hd a V (C.law μ) (C.law_nonneg μ hp) (C.law_sum μ hn) hv gain)
  have hdim : finrank Bit (Tape m) = m.choose 3 := by
    unfold Tape
    rw [finrank_pi, triple_card]
  rw [hdim] at hg
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  nlinarith only [hg, mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end GP.OneLayer
