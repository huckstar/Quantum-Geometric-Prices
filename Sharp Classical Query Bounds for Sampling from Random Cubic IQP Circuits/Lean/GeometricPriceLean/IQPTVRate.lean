import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit error budget for multidimensional smoothing

The prefactor is bounded using the dimension restriction. Each tail pays
at least four copies of the target exponent. The dimension factors and the
prefactor together consume at most two copies.
-/
namespace GP.TVRate
open Real

theorem prefactor (u : ℝ) (hu : 64 ≤ u) (D : ℕ) (hd : (D : ℝ) ≤ u) :
    (2 * u^20)^D * u^D ≤ Real.exp (u^6) := by
  have hpos : 0 < u := by linarith
  have hone : 1 ≤ u := by linarith
  have htwo : 2 ≤ Real.exp u := by linarith only [Real.add_one_le_exp u, hu]
  have hsmall : u ≤ Real.exp u := by linarith only [Real.add_one_le_exp u]
  have hbase : 2 * u^20 * u ≤ Real.exp (22 * u) := by
    calc
      _ ≤ Real.exp u * (Real.exp u)^20 * Real.exp u :=
        mul_le_mul (mul_le_mul htwo (pow_le_pow_left₀ hpos.le hsmall _) (by positivity)
          (Real.exp_pos _).le) hsmall hpos.le (by positivity)
      _ = Real.exp (22 * u) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hbase D).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hpow : 22 ≤ u^4 := by
    have := pow_le_pow_right₀ hone (show 1 ≤ 4 by decide)
    rw [pow_one] at this
    linarith only [this, hu]
  nlinarith only [mul_le_mul_of_nonneg_right hd hpos.le,
    mul_le_mul_of_nonneg_right hpow (sq_nonneg u)]

theorem tail_exponents (u : ℝ) (hu : 64 ≤ u) :
    -(u^20) ≤ -(4 * u^6) ∧
    -((u^5)^2)/(u^2)/2 ≤ -(4 * u^6) ∧
    -((u^20)^2)/8 ≤ -(4 * u^6) := by
  have hpos : 0 < u := by linarith
  have hone : 1 ≤ u := by linarith
  have hscale : 32 * u^6 ≤ u^8 := by
    have hsq : 32 ≤ u^2 := by nlinarith only [hu]
    nlinarith only [mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ u^6)]
  have hneg : 0 ≤ u^6 := by positivity
  have he : -((u^5)^2)/(u^2)/2 = -(u^8)/2 := by field_simp; ring
  rw [he]
  have hl := pow_le_pow_right₀ hone (show 8 ≤ 20 by decide)
  have hh := pow_le_pow_right₀ hone (show 8 ≤ 40 by decide)
  constructor
  · linarith only [hscale, hl, hneg]
  constructor
  · linarith only [hscale, hneg]
  · nlinarith only [hscale, hh]

theorem bound (u : ℝ) (hu : 64 ≤ u) (D : ℕ) (hd : (D:ℝ) ≤ u) :
    (2*u^20)^D * u^D *
      (Real.exp (-(u^20)) + 2*((D:ℝ)*(2*Real.exp (-((u^5)^2)/(u^2)/2)))) +
      D*(4*Real.exp (-((u^20)^2)/8)) ≤ Real.exp (-(u^6)) := by
  have hpos : 0 < u := by linarith
  have hone : 1 ≤ u := by linarith
  obtain ⟨h₁, h₂, h₃⟩ := tail_exponents u hu
  let A := Real.exp (u^6)
  let B := Real.exp (-(4 * u^6))
  have ha : 1 ≤ A := one_le_exp (by positivity)
  have hb : 0 ≤ B := (exp_pos _).le
  have hn : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hsmall : 1 + 8 * (D : ℝ) ≤ A := by
    have hs := pow_le_pow_right₀ hone (show 2 ≤ 6 by decide)
    unfold A
    nlinarith only [Real.add_one_le_exp (u^6), hu, hd, hs]
  have hinner : Real.exp (-(u^20)) + 2*((D:ℝ)*(2*Real.exp (-((u^5)^2)/(u^2)/2)))
      ≤ B + 2*((D:ℝ)*(2*B)) :=
    add_le_add (Real.exp_le_exp.mpr h₁)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) zero_le_two) hn) zero_le_two)
  have hout : (D:ℝ)*(4*Real.exp (-((u^20)^2)/8)) ≤ A * (D*(4*B)) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₃)
      (by norm_num : (0:ℝ) ≤ 4)) hn).trans (le_mul_of_one_le_left (by positivity) ha)
  calc
    _ ≤ A * (B + 2*((D:ℝ)*(2*B))) + A * (D*(4*B)) :=
      add_le_add (mul_le_mul (prefactor u hu D hd) hinner (by positivity)
        (zero_le_one.trans ha)) hout
    _ = A * ((1 + 8*(D:ℝ)) * B) := by ring
    _ ≤ A * (A * B) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsmall hb) (zero_le_one.trans ha)
    _ = Real.exp (-(2*u^6)) := by
      unfold A B
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [show 0 ≤ u^6 by positivity])

end GP.TVRate
