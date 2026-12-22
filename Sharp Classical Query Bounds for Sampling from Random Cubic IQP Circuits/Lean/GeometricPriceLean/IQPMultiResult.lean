import GeometricPriceLean.IQPMultiCF
import GeometricPriceLean.IQPMultiRead

/-!
# Cost of a common kernel and fixed-wiring samplers at polynomial depth

Here n is the number L of layers in the paper. C is any fixed exponent.
Every other circuit, public sign, and sampler parameter is quantified
after the threshold in m. All sampler coins are averaged before TV.
-/
noncomputable section
namespace GP.Multi
open GP.Cubic GP.Paths GP.Fibers Finset Filter Module
open GP.Fixed (width dimConstant remainder)
open GP.OneLayer (τ K)
open scoped BigOperators

variable {m n : ℕ}

theorem second_moment (a : Public m n) (hn : 0 < n) (hs : 16 ≤ Single.root m) :
    Fixed.secondMoment (prob a) ≤ 3 + Single.err m := by
  have hc : (0:ℝ) < Fintype.card (Site m) := by positivity
  have he (X : Input m n) (y : Site m) :
      (Fixed.score (prob a) X y)^2 = |score a X y|^4 := by
    rw [Fixed.score,prob, mul_div_cancel₀ _ hc.ne', show 4 = 2 * 2 by decide, pow_mul, sq_abs]
  rw [Fixed.secondMoment, expect_comm]
  apply expect_le univ_nonempty
  intro y _
  simp_rw [he]
  have hne : (List.finRange n).reverse ≠ [] := by
    intro h
    have ht := congrArg List.length h
    simp at ht
    omega
  have hd : (List.finRange n).reverse.Nodup := by simp; exact List.nodup_finRange n
  have h := even_moment a _ hd hne y 4 hs (by norm_num; linarith) (by decide)
  rw [show Wick.gaussian 1 4 = 3 by norm_num [Wick.gaussian]] at h
  exact h

/-- Uniform guessing converges to the same limit for all admitted depths. -/
theorem uniform_error (C ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (m:ℝ)^C → ∀ a : Public m n,
      |(𝔼 X, Cells.tv (prob a X) (Guess.uniform m)) - τ| ≤ ε := by
  filter_upwards [pair_limits C ε he] with m h
  intro n hn hg a
  rw [tv_mean, ← Fintype.expect_const (ι := Site m) τ, ← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty (fun y _ => (h n hn hg a 0 y).2.2))

/-- Upper construction following Theorem 3, with actual finite strategies. -/
theorem sampler_gain (C : ℝ) {γ : ℝ} (hγ : 0 < γ) (hτ : γ < τ) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (m:ℝ)^C → ∀ a : Public m n,
      (∀ z, 0 ≤ seedMass a r z) ∧ (∑ z, seedMass a r z = 1) ∧
      (∀ X, (∑ z : Seed m n, seedMass a r z * (finrank Bit ((sampler z).space X) : ℝ)) =
        r * ((n * m.choose 3 : ℕ) : ℝ)) ∧
      (𝔼 X, Cells.tv (prob a X) (Lower.law (seedMass a r) sampler X)) ≤ τ - γ :=
  gain uniform_error C hγ hτ

/-- Theorem 18, Eq. (H1). Writing the uniform o(1) with an arbitrary positive
tolerance avoids choosing an implicit rate of convergence. -/
theorem fixed_lower (C ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (m:ℝ)^C →
    ∀ (a : Public m n) (V : Submodule Bit (Input m n))
      (Q : Input m n → Site m → ℝ),
      (∀ X y, 0 ≤ Q X y) → (∀ X, ∑ y, Q X y = 1) →
      (∀ X b, b ∈ V → Q (X+b) = Q X) →
      τ - K * (7/8 : ℝ) ^ ((finrank Bit V : ℝ) / (2 * width m)) - ε ≤
        𝔼 X, Cells.tv (prob a X) (Q X) := by
  classical
  obtain ⟨k,hk,hr⟩ := ((Single.err_zero.eventually (gt_mem_nhds zero_lt_one)).and
    ((Fixed.remainder_tendsto Independent.p Single.err_zero).eventually (gt_mem_nhds he))).exists
  let δ := Single.err k
  have hδ : 0 < δ := Real.exp_pos _
  have hsmall : remainder Independent.p δ ≤ ε := le_of_lt hr
  filter_upwards [eventually_ge_atTop 3, pair_limits C δ hδ,
    Single.root_grows.eventually (eventually_ge_atTop 16),
    Single.err_zero.eventually (gt_mem_nhds hδ)] with m hm hl hs hε
  intro n hn hg a V Q hQ nQ invQ
  letI : Fintype V := Fintype.ofFinite V
  refine (sub_le_sub_left hsmall _).trans ?_
  refine Fixed.fixed_bound V (prob a) Q Independent.p_pos Independent.p_lt_one
    hδ.le (le_of_lt hk) (fun X => (prob_normalized a X).1) hQ
    (fun X => (prob_normalized a X).2) nQ invQ (fun b => rho b.val)
    ?_ (layered_bias V hm) ?_ ?_
  · intro b
    rw [pair_score]
    exact expect_le univ_nonempty fun y _ => (hl n hn hg a b.val y).1
  · exact (second_moment a hn hs).trans (add_le_add le_rfl (le_of_lt hε))
  · rw [original_eq]
    apply expect_le univ_nonempty
    intro y _
    rw [clipped_expectation, Ideal.first_probability]
    exact (hl n hn hg a 0 y).2.1

/-- Theorem 18, uniform dimension consequence. -/
theorem dimension (C : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (m:ℝ)^C →
    ∀ (a : Public m n) (V : Submodule Bit (Input m n))
      (Q : Input m n → Site m → ℝ),
      (∀ X y, 0 ≤ Q X y) → (∀ X, ∑ y, Q X y = 1) →
      (∀ X b, b ∈ V → Q (X+b) = Q X) →
      (𝔼 X, Cells.tv (prob a X) (Q X)) ≤ τ - γ →
      (finrank Bit V : ℝ) ≤ dimConstant γ K * (m:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 3, fixed_lower C (γ/2) (by positivity)] with m hm hl
  intro n hn hg a V Q hp hq hi ht
  exact Fixed.dimension_bound hm hγ OneLayer.K_pos le_rfl ht (hl n hn hg a V Q hp hq hi)

/-- Corollary 19. The seed space is arbitrary finite and the wiring fixed.
Free affine gates and affine offsets depending on the seed are permitted. -/
theorem gate_lower (C : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (m:ℝ)^C →
    ∀ (a : Public m n) (Ω : Type) [Fintype Ω]
      (D : Gates.Circuit (Input m n) Ω m 0) (μ : Ω → ℝ),
      (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
      (𝔼 X, Cells.tv (prob a X) (D.law μ X)) ≤ τ - γ →
      ((n * m.choose 3 : ℕ) : ℝ) / 2 - (dimConstant γ K + 1) / 2 * (m:ℝ)^2 ≤ D.cost := by
  filter_upwards [eventually_ge_atTop 3, dimension C hγ] with m hm hd
  intro n hn hg a Ω _ D μ hp hnμ ht
  have hl := D.cost_of_kernel_bound μ (D := dimConstant γ K * (m:ℝ)^2)
    (fun V hi => hd n hn hg a V (D.law μ) (D.law_nonneg μ hp) (D.law_sum μ hnμ) hi ht)
  have hdim : finrank Bit (Input m n) = n * m.choose 3 := by
    rw [(flatten m n).finrank_eq, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin, triple_card]
  rw [hdim] at hl
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  nlinarith only [hl, mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end GP.Multi
