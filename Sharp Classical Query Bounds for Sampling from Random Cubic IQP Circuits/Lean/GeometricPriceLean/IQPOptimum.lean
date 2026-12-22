import GeometricPriceLean.IQPOneLayer
import GeometricPriceLean.IQPGuess
import GeometricPriceLean.IQPThreshold

/-!
# Optimal error for an uninformative common sketch

A kernel with dimension growing faster than m² includes the important
special case V = ⊤. In that case the sampler gets no information at all.
The order of infimum, mean, and absolute value is part of the definition.
-/
noncomputable section
namespace GP.OneLayer
open Filter Real Finset Module GP.Cubic GP.Paths GP.Fixed
open GP.Cells (tv)
open scoped BigOperators

variable {m : ℕ}

def errors (a : Site m → Bit) (V : Submodule Bit (Tape m)) : Set ℝ :=
  {e | ∃ Q : Tape m → Site m → ℝ, (∀ x y, 0 ≤ Q x y) ∧
    (∀ x, ∑ y, Q x y = 1) ∧ (∀ x b, b ∈ V → Q (x+b) = Q x) ∧
    e = 𝔼 x, tv (Single.law a x) (Q x)}

theorem uniform_mem (a : Site m → Bit) (V : Submodule Bit (Tape m)) :
    (𝔼 x, tv (Single.law a x) (Guess.uniform m)) ∈ errors a V :=
  ⟨fun _ => Guess.uniform m, fun _ _ => by unfold Guess.uniform; positivity,
    fun _ => Guess.uniform_sum m, fun _ _ _ => rfl, rfl⟩

theorem errors_bdd (a : Site m → Bit) (V : Submodule Bit (Tape m)) :
    BddBelow (errors a V) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, _, _, _, rfl⟩
  exact Finset.expect_nonneg (fun _ _ => by unfold tv; positivity)

/-- Best achievable TV for a deterministic common kernel, allowing any
randomized output map on its cosets. -/
theorem optimum (a : ∀ m, Site m → Bit) (V : ∀ m, Submodule Bit (Tape m))
    (hd : ∀ C : ℝ, ∀ᶠ m : ℕ in atTop, C * (m:ℝ)^2 < (finrank Bit (V m):ℝ)) :
    Tendsto (fun m => sInf (errors (a m) (V m))) atTop (nhds τ) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hγ : 0 < (τ-b)/2 := by linarith only [hb]
    filter_upwards [dimension hγ, hd (dimConstant ((τ-b)/2) K)] with m hm h
    refine lt_of_lt_of_le (show b < τ - (τ-b)/2 by linarith only [hb])
      (le_csInf ⟨_, uniform_mem _ _⟩ ?_)
    rintro _ ⟨Q, hp, hn, hi, rfl⟩
    exact (not_le.mp (fun hle => (not_le.mpr h) (hm _ _ _ hp hn hi hle))).le
  · intro b hb
    filter_upwards [(Guess.convergence a).eventually (gt_mem_nhds hb)] with m h
    exact lt_of_le_of_lt (csInf_le (errors_bdd _ _) (uniform_mem _ _)) h

theorem no_input_errors (a : Site m → Bit) :
    errors a ⊤ = {e | ∃ q : Site m → ℝ, (∀ y, 0 ≤ q y) ∧
      (∑ y, q y = 1) ∧ e = 𝔼 x, tv (Single.law a x) q} := by
  ext e
  constructor
  · rintro ⟨Q, hp, hn, hv, rfl⟩
    refine ⟨Q 0, hp 0, hn 0, ?_⟩
    have he (x : Tape m) : Q x = Q 0 := by simpa using hv 0 x Submodule.mem_top
    exact Finset.expect_congr rfl (fun x _ => by rw [he x])
  · rintro ⟨q, hp, hn, rfl⟩
    exact ⟨fun _ => q, fun _ => hp, fun _ => hn, fun _ _ _ => rfl, rfl⟩

/-- The endpoint of the individual-query theorem where every bit is unread.
The infimum ranges over all input-independent randomized outputs. -/
theorem no_input (a : ∀ m, Site m → Bit) :
    Tendsto (fun m => sInf {e | ∃ q : Site m → ℝ, (∀ y, 0 ≤ q y) ∧
      (∑ y, q y = 1) ∧ e = 𝔼 x, tv (Single.law (a m) x) q}) atTop (nhds τ) := by
  simp_rw [← no_input_errors]
  apply optimum
  intro C
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (6*C+3)), eventually_ge_atTop 3] with m hm hm'
  have hdim : finrank Bit (Tape m) = m.choose 3 := by
    unfold Tape
    rw [finrank_pi, triple_card]
  simp only [finrank_top, hdim, Threshold.cast_choose_three]
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  change 6*C+3 < (m:ℝ) at hm
  nlinarith only [mul_lt_mul_of_pos_right hm (sq_pos_of_pos hmpos), hmpos]

end GP.OneLayer
