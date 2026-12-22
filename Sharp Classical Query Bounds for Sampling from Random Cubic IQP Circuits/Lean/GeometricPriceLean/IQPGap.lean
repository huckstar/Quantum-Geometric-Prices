import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Interpolation of the test probabilities in Appendix I.1. -/
namespace GP.Gap

open Set

/-- Adding the quadratic compensates for a negative second derivative. -/
theorem compensated (q q' q'' : ℝ → ℝ)
    (d : ∀ x, HasDerivAt q (q' x) x) (d' : ∀ x, HasDerivAt q' (q'' x) x)
    (curv : ∀ x, -8 ≤ q'' x) :
    ConvexOn ℝ univ (fun x => q x + 4*x^2) := by
  have h : ∀ x : ℝ, HasDerivAt (fun y => q y + 4*y^2) (q' x + 8*x) x := by
    intro x
    convert (d x).add (((hasDerivAt_id' x).pow 2).const_mul 4) using 1
    ring
  have h' : ∀ x : ℝ, HasDerivAt (fun y => q' y + 8*y) (q'' x + 8) x := by
    intro x
    convert (d' x).add ((hasDerivAt_id' x).const_mul 8) using 1
    ring
  exact convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).hasDerivWithinAt)
    (fun x _ => (h' x).hasDerivWithinAt) (fun x _ => by linarith [curv x])

/-- On a cell of width 1/100, the interpolation loss is at most 1/10000. -/
theorem step {q : ℝ → ℝ} {a x b M : ℝ}
    (cv : ConvexOn ℝ univ (fun t => q t + 4*t^2))
    (hx : a ≤ x) (hy : x ≤ b) (w : b = a + 1/100)
    (ha : q a ≤ M) (hb : q b ≤ M) : q x ≤ M + 1/10000 := by
  let u := 100 * (b - x)
  let v := 100 * (x - a)
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 ≤ v := by unfold v; linarith
  have hs : u + v = 1 := by unfold u v; linarith
  have h := cv.2 (mem_univ a) (mem_univ b) hu hv hs
  simp only [smul_eq_mul] at h
  have he : u*a + v*b = x := by unfold u v; rw [w]; ring
  rw [he] at h
  have hquad : u*a^2 + v*b^2 - x^2 = (x-a)*(b-x) := by unfold u v; rw [w]; ring
  have hprod : 4*(x-a)*(b-x) ≤ 1/10000 := by rw [w]; nlinarith [sq_nonneg (x-a-1/200)]
  nlinarith only [h, hquad, hprod, mul_le_mul_of_nonneg_left ha hu,
    mul_le_mul_of_nonneg_left hb hv, congrArg (fun z => z*M) hs]

theorem interpolate {q : ℝ → ℝ} {x M : ℝ}
    (cv : ConvexOn ℝ univ (fun t => q t + 4*t^2))
    (hx : 0 ≤ x) (n : ℕ) (hy : x ≤ (n:ℝ)/100)
    (hg : ∀ i : ℕ, i ≤ n → q ((i:ℝ)/100) ≤ M) : q x ≤ M + 1/10000 := by
  induction n with
  | zero =>
    norm_num at hy
    have h := hg 0 le_rfl
    norm_num at h
    rw [le_antisymm hy hx]
    linarith
  | succ n ih =>
    by_cases h : x ≤ (n:ℝ)/100
    · exact ih h (fun i hi => hg i (by omega))
    · exact step cv (le_of_not_ge h) hy (by push_cast; ring) (hg n (by omega))
        (hg (n+1) le_rfl)

open MeasureTheory

/-- A twice differentiable unnormalized mass with the given grid bound
is uniformly bounded on the real line. -/
theorem uniform {q q' q'' : ℝ → ℝ} (d : ∀ x, HasDerivAt q (q' x) x)
    (d' : ∀ x, HasDerivAt q' (q'' x) x) (curv : ∀ x, -16 ≤ q'' x)
    (clip : ∀ t, q t ≤ q (min |t| 4.26))
    (grid : ∀ i : ℕ, i ≤ 426 → q ((i:ℝ)/100) ≤ 1.791921) (t : ℝ) :
    q t ≤ 1.792121 := by
  have cv := compensated (fun x => q x / 2) (fun x => q' x / 2) (fun x => q'' x / 2)
    (fun x => (d x).div_const 2) (fun x => (d' x).div_const 2)
    (fun x => by linarith [curv x])
  have h := interpolate (x := min |t| 4.26) (M := 1.791921 / 2) cv
    (le_min (abs_nonneg _) (by norm_num)) 426 (le_trans (min_le_right _ _) (by norm_num))
    (fun i hi => div_le_div_of_nonneg_right (grid i hi) (by norm_num))
  linarith [clip t]

/-- The event separates the target from every probability mixture of shifts. -/
theorem mixture_gap {p : ℝ} {q : ℝ → ℝ} (hp : 1.824869 ≤ p)
    (hq : ∀ t, q t ≤ 1.792121) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable q ν) :
    0.01302 < (p - ∫ t, q t ∂ν) / Real.sqrt (2*Real.pi) := by
  have hm := integral_mono hi (integrable_const (μ := ν) (1.792121 : ℝ)) hq
  simp [Measure.real] at hm
  have hc : Real.sqrt (2*Real.pi) < 2.51 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d4])
  have hpos : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by linarith [Real.pi_pos])
  apply (lt_div_iff₀ hpos).mpr
  linarith

end GP.Gap
