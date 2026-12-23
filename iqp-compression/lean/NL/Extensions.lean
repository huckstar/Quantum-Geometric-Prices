import NL.SpectralCubic
import NL.Encoder

/-!
# Three extensions of the finite formulation

A randomized choice of a stored message can be made deterministic when
error is averaged over the message. A cubic inequality for the savings
implies every fixed leading-rate estimate. Finally, constant, linear and
quadratic public phases have zero third polarization.
-/
namespace GP.Nonlinear
noncomputable section
open Finset
local notation "k₂" => ZMod 2

/-- Pointwise minimization for any finite random choice of message. -/
theorem deterministic_choice {X Z : Type*} [Fintype Z] (loss prob : X → Z → ℝ)
    (hp : ∀ x z, 0 ≤ prob x z) (ht : ∀ x, ∑ z, prob x z = 1) :
    ∃ encode : X → Z, ∀ x, loss x (encode x) ≤ ∑ z, prob x z * loss x z := by
  classical
  have pick (x : X) : ∃ u, ∀ z, loss x u ≤ loss x z := by
    have h : (univ : Finset Z).Nonempty := by
      by_contra hn
      have hz := ht x
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hz
      exact zero_ne_one hz
    obtain ⟨u,_,hu⟩ := exists_min_image univ (loss x) h
    exact ⟨u,fun z => hu z (mem_univ _)⟩
  choose f hf using pick
  refine ⟨f,fun x => ?_⟩
  calc
    _ = ∑ z, prob x z * loss x (f x) := by rw [← sum_mul, ht, one_mul]
    _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hf x z) (hp x z)

/-- Randomized preprocessing with error averaged for each stored law. -/
theorem randomized_reduction {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : X → Y → ℝ) (Q : Z → Y → ℝ) (prob : X → Z → ℝ)
    (hp : ∀ x z, 0 ≤ prob x z) (ht : ∀ x, ∑ z, prob x z = 1)
    (he : uavg (fun x => ∑ z, prob x z * densityTV (W x) (Q z)) ≤ 1/100) :
    ∃ encode : X → Z, uavg (fun x => densityTV (W x) (Q (encode x))) ≤ 1/100 := by
  obtain ⟨encode,henc⟩ := deterministic_choice (fun x z => densityTV (W x) (Q z)) prob hp ht
  exact ⟨encode, (uavg_mono henc).trans he⟩

namespace Parameters

lemma choose_three_lower (m : ℕ) (hm : 4 ≤ m) : m^3 ≤ 24 * m.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, mul_one, show Nat.factorial 3 = 6 by decide] at h
  have h2 : m ≤ 2*(m-2) := by omega
  have h1 : m ≤ 2*(m-1) := by omega
  have hl := Nat.mul_le_mul h2 (Nat.mul_le_mul_right m h1)
  linarith only [h,hl]

/-- A savings inequality with any explicit constant implies arbitrarily
close-to-one rates for sufficiently large m. -/
theorem leading_rate {m k D C : ℕ} (A : ℕ) (hm : 4 ≤ m)
    (hsize : (24*(A+1)*C)^3 ≤ m) (hprice : m.choose 3 ≤ k+D)
    (hsave : D^3 ≤ C^3*m^8) : A * m.choose 3 ≤ (A+1)*k := by
  have h : (24*(A+1)*D)^3 ≤ (m^3)^3 := by
    rw [mul_pow]
    calc
      _ ≤ (24*(A+1))^3 * (C^3*m^8) := Nat.mul_le_mul_left _ hsave
      _ = (24*(A+1)*C)^3 * m^8 := by ring
      _ ≤ m*m^8 := Nat.mul_le_mul_right _ hsize
      _ = _ := by ring
  have hD : 24*((A+1)*D) ≤ 24 * m.choose 3 := by
    rw [← mul_assoc]
    exact ((Nat.pow_le_pow_iff_left (n:=3) (by decide)).mp h).trans (choose_three_lower m hm)
  have hc := Nat.le_of_mul_le_mul_left hD (by decide)
  linarith only [hc, Nat.mul_le_mul_left (A+1) hprice]

theorem leading_rate_gap {m k : ℕ} (A : ℕ) (hm : 4 ≤ m)
    (hsize : (24*(A+1)*4100000)^3 ≤ m)
    (hgap : (m.choose 3 - k)^3 ≤ 4100000^3*m^8) : A * m.choose 3 ≤ (A+1)*k :=
  leading_rate A hm hsize (by omega) hgap

end Parameters

namespace SpectralCubic

variable {V : Type*} [AddCommGroup V] [Module k₂ V]

def publicPhase (c : k₂) (L : V →ₗ[k₂] k₂) (Q : V →ₗ[k₂] V →ₗ[k₂] k₂)
    (x : V) : k₂ := c + L x + Q x x

theorem public_quadratic (c : k₂) (L : V →ₗ[k₂] k₂) (Q : V →ₗ[k₂] V →ₗ[k₂] k₂) :
    Public (publicPhase c L Q) := by
  intro h x y
  simp only [d3, publicPhase, map_zero, map_add, LinearMap.zero_apply, LinearMap.add_apply]
  ring

/-- A phase polynomial on the actual wire set. An ordered matrix can encode
all distinct quadratic gates by putting each coefficient on one orientation. -/
def publicGates {n p : ℕ} (c : k₂) (L : CSite n p → k₂) (Q : CSite n p × CSite n p → k₂)
    (x : CPoint n p) : k₂ := c + (∑ i, L i * cCoord x i) +
      ∑ ij, Q ij * (cCoord x ij.1 * cCoord x ij.2)

theorem public_gates {n p : ℕ} (c : k₂) (L : CSite n p → k₂)
    (Q : CSite n p × CSite n p → k₂) : Public (publicGates c L Q) := by
  let ℓ : CPoint n p →ₗ[k₂] k₂ := ∑ i, L i • coordMap i
  let B : CPoint n p →ₗ[k₂] CPoint n p →ₗ[k₂] k₂ := ∑ ij : CSite n p × CSite n p,
    Q ij • (coordMap ij.1).smulRight (coordMap ij.2)
  have hg : publicGates c L Q = publicPhase c ℓ B := by
    funext x
    simp only [publicGates, publicPhase, ℓ, B, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, smul_eq_mul, show ∀ i, coordMap i x = cCoord x i from fun i => rfl]
  rw [hg]
  exact public_quadratic _ _ _

end SpectralCubic
end
end GP.Nonlinear
