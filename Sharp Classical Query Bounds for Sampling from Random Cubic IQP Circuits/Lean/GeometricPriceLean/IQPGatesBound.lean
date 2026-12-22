import GeometricPriceLean.IQPFixed
import GeometricPriceLean.IQPGates
import GeometricPriceLean.IQPDimension
import GeometricPriceLean.IQPCells
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# From the common-kernel estimate to a fixed-wiring gate count

The quantitative estimate on coset-invariant output laws is an explicit
hypothesis. Its remainder must be uniform in the law and the kernel.
The proofs below instantiate the estimate at the sketch computed from
the circuit itself and derive the fixed-gain corollary. The final
statement uses a positive part since a circuit may have more than M/2
binary gates.
-/

noncomputable section

namespace GP.Gates

open GP.Cells GP.Fixed Module Filter Asymptotics
open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] {M m : ℕ}

/-- Mean total variation, taking the random-tape mixture before TV. -/
def error (P Q : Word M → Word m → ℝ) : ℝ :=
  𝔼 x, tv (P x) (Q x)

/-- The uniform fixed-sketch estimate at one size. The input has M
coefficient bits and the output has m bits. -/
def FixedEstimate (P : Word M → Word m → ℝ) (τ K err : ℝ) : Prop :=
  ∀ (U : Submodule Bit (Word M)) (Q : Word M → Word m → ℝ),
    (∀ x y, 0 ≤ Q x y) → (∀ x, ∑ y, Q x y = 1) →
    (∀ x b, b ∈ U → Q (x+b) = Q x) →
    τ - K * (7/8 : ℝ) ^ ((finrank Bit U : ℝ) / (2 * width m)) - err ≤ error P Q

/-- The output dimension term is explicit. This holds for all finite
seed distributions, in particular for independent uniform seed bits. -/
theorem fixed_wiring (C : Circuit (Word M) Ω m 0) (μ : Ω → ℝ)
    (hμ : ∀ r, 0 ≤ μ r) (hn : ∑ r, μ r = 1)
    (P : Word M → Word m → ℝ) {γ K τ err : ℝ}
    (hm : 3 ≤ m) (hγ : 0 < γ) (hK : 0 < K) (herr : err ≤ γ / 2)
    (hgain : error P (C.law μ) ≤ τ - γ) (h1 : FixedEstimate P τ K err) :
    (M : ℝ) / 2 - (dimConstant γ K * (m : ℝ)^2 + m) / 2 ≤ C.cost := by
  have h := C.cost_of_kernel_bound μ (D := dimConstant γ K * (m : ℝ)^2)
    (fun U fixedQ => dimension_bound hm hγ hK herr hgain
      (h1 U (C.law μ) (C.law_nonneg μ hμ) (C.law_sum μ hn) fixedQ))
  have hM : finrank Bit (Word M) = M := by
    unfold Word
    rw [finrank_pi, Fintype.card_fin]
  rwa [hM] at h

section Families

variable {size seed : ℕ → ℕ}
variable (C : ∀ m, Circuit (Word (size m)) (Word (seed m)) m 0)
    (μ : ∀ m, Word (seed m) → ℝ)
    (hμ : ∀ m r, 0 ≤ μ m r) (hn : ∀ m, ∑ r, μ m r = 1)
    (P : ∀ m, Word (size m) → Word m → ℝ)
    {γ K τ : ℝ} {err : ℕ → ℝ}
    (hγ : 0 < γ) (hK : 0 < K) (herr : Tendsto err atTop (nhds 0))
    (hgain : ∀ᶠ m in atTop, error (P m) ((C m).law (μ m)) ≤ τ - γ)
    (h1 : ∀ᶠ m in atTop, FixedEstimate (P m) τ K (err m))

include hμ hn hγ hK herr hgain h1

/-- An explicit eventual lower bound with a coefficient independent of
input size, number of layers, seed length and program wiring. -/
theorem fixed_wiring_eventually :
    ∀ᶠ m in atTop, (size m : ℝ) / 2 - (dimConstant γ K + 1) / 2 * (m : ℝ)^2
      ≤ (C m).cost := by
  filter_upwards [eventually_ge_atTop 3, hgain, h1,
    herr.eventually (gt_mem_nhds (show 0 < γ / 2 by positivity))] with m hm hg he hr
  have h := fixed_wiring (C m) (μ m) (hμ m) (hn m) (P m) hm hγ hK (le_of_lt hr) hg he
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  nlinarith only [h, mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- The positive deficit below half the input size is O(m²). -/
theorem fixed_wiring_isBigO :
    (fun m => max ((size m : ℝ) / 2 - (C m).cost) 0) =O[atTop] (fun m => (m : ℝ)^2) := by
  apply IsBigO.of_bound ((dimConstant γ K + 1) / 2)
  filter_upwards [fixed_wiring_eventually C μ hμ hn P hγ hK herr hgain h1] with m h
  have h0 : 0 ≤ (dimConstant γ K + 1) / 2 * (m : ℝ)^2 := by
    unfold dimConstant
    positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    abs_of_nonneg (sq_nonneg _)]
  exact max_le (by linarith only [h]) h0

end Families

/-- The uniform quantitative estimates on the ideal law used in
the fixed-kernel test. Underlying Gaussian limits and cubic fiber
estimates must be supplied to establish these conditions. -/
structure IdealEstimates (P : Word M → Word m → ℝ) (p τ ε : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  normalized : ∀ x, ∑ y, P x y = 1
  moment : secondMoment P ≤ 3 + ε
  originalScore : original P ≤ p - τ + ε
  correlation : ∀ (U : Submodule Bit (Word M)) [Fintype U], ∃ ρ : U → ℝ,
    (∀ b : U, pairScore P p b.val ≤ p * (1-p) * ρ b ^ 2 + ε) ∧
    (𝔼 b : U, ρ b ^ 2) ≤ (7/8 : ℝ)^((finrank Bit U : ℝ) / width m)

theorem estimate_of_ideal {P : Word M → Word m → ℝ} {p τ ε : ℝ}
    (hp0 : 0 < p) (hp : p < 1) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (h : IdealEstimates P p τ ε) :
    FixedEstimate P τ (Real.sqrt (3*p/(1-p))) (remainder p ε) := by
  classical
  intro U Q hQ nQ fixedQ
  letI : Fintype U := Fintype.ofFinite U
  obtain ⟨ρ, hpair, hbias⟩ := h.correlation U
  exact fixed_bound U P Q hp0 hp he he1 h.nonneg hQ h.normalized nQ fixedQ
    ρ hpair hbias h.moment h.originalScore

/-- Composition from the ideal moment and correlation estimates all
the way to the gate-count corollary, including the randomized law and
the choice of its common kernel. -/
theorem gates_of_ideal {size seed : ℕ → ℕ}
    (C : ∀ m, Circuit (Word (size m)) (Word (seed m)) m 0)
    (μ : ∀ m, Word (seed m) → ℝ)
    (hμ : ∀ m r, 0 ≤ μ m r) (hn : ∀ m, ∑ r, μ m r = 1)
    (P : ∀ m, Word (size m) → Word m → ℝ)
    {γ p τ : ℝ} {ε : ℕ → ℝ}
    (hγ : 0 < γ) (hp0 : 0 < p) (hp : p < 1)
    (he : ∀ᶠ m in atTop, 0 ≤ ε m) (hε : Tendsto ε atTop (nhds 0))
    (hgain : ∀ᶠ m in atTop, error (P m) ((C m).law (μ m)) ≤ τ - γ)
    (hideal : ∀ᶠ m in atTop, IdealEstimates (P m) p τ (ε m)) :
    (fun m => max ((size m : ℝ) / 2 - (C m).cost) 0) =O[atTop] (fun m => (m : ℝ)^2) := by
  have hk : 0 < Real.sqrt (3*p/(1-p)) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) (sub_pos.mpr hp))
  refine fixed_wiring_isBigO C μ hμ hn P hγ hk (remainder_tendsto p hε) hgain ?_
  filter_upwards [he, hideal, hε.eventually (gt_mem_nhds zero_lt_one)] with m hm hi h1
  exact estimate_of_ideal hp0 hp hm (le_of_lt h1) hi

end GP.Gates
