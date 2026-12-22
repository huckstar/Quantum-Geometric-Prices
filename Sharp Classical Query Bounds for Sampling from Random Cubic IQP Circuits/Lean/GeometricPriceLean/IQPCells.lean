import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Real.Sqrt

/-!
# Finite identities for the cubic IQP sampler

A site is a Boolean assignment. A gate contributes -1 exactly when its
coefficient and all three of its input bits are true. The theorems work for
arbitrary finite sets of triples, hence also for increasing triples.

The real factor 'b' attached to each site can include the public phase, the
Walsh character for the requested output, and the scale of the cell sum.
The cell family and these factors are fixed before comparing completions.
These results concern exact finite identities and make no distributional
assumptions on the coefficients.
-/

noncomputable section

namespace GP.Cells

open scoped BigOperators

variable {V I Y : Type*}

abbrev Site (V : Type*) := V → Bool
abbrev Triple (V : Type*) := V × V × V

def cubic (x : Site V) (t : Triple V) : Bool :=
  x t.1 && x t.2.1 && x t.2.2

def signBit (b : Bool) : ℝ := if b then -1 else 1

/-- The sign from all gates indexed by T. -/
def phase (T : Finset (Triple V)) (a : Triple V → Bool) (x : Site V) : ℝ :=
  ∏ t ∈ T, signBit (a t && cubic x t)

/-- Sum over the sites of one cell. -/
def cellSum (C : Finset (Site V)) (T : Finset (Triple V))
    (a : Triple V → Bool) (b : Site V → ℝ) : ℝ :=
  ∑ x ∈ C, phase T a x * b x

/-- The activation pattern is constant across C for all omitted gates U. -/
def Frozen (C : Finset (Site V)) (U : Finset (Triple V)) : Prop :=
  ∃ z : Site V, ∀ x ∈ C, ∀ t ∈ U, cubic x t = cubic z t

/-- Every omitted monomial is zero throughout the cell. -/
def Vanishes (C : Finset (Site V)) (U : Finset (Triple V)) : Prop :=
  ∀ x ∈ C, ∀ t ∈ U, cubic x t = false

theorem phase_sq (U : Finset (Triple V)) (a : Triple V → Bool) (x : Site V) :
    phase U a x ^ 2 = 1 := by
  unfold phase
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one ?_
  intro t _
  cases a t && cubic x t <;> simp [signBit]

/-- On a common activation pattern all completions act by a single sign. -/
theorem cellSum_factor {C : Finset (Site V)} {U : Finset (Triple V)}
    {z : Site V} (h : ∀ x ∈ C, ∀ t ∈ U, cubic x t = cubic z t)
    (a : Triple V → Bool) (b : Site V → ℝ) :
    cellSum C U a b = phase U a z * ∑ x ∈ C, b x := by
  unfold cellSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have he : phase U a x = phase U a z := by
    refine Finset.prod_congr rfl ?_
    intro t ht
    rw [h x hx t ht]
  rw [he]

/-- The sign may change, but its square is always one. -/
theorem frozen_square {C : Finset (Site V)} {U : Finset (Triple V)}
    (h : Frozen C U) (a : Triple V → Bool) (b : Site V → ℝ) :
    cellSum C U a b ^ 2 = (∑ x ∈ C, b x) ^ 2 := by
  obtain ⟨z, hz⟩ := h
  rw [cellSum_factor hz, mul_pow, phase_sq, one_mul]

theorem vanishing_signed {C : Finset (Site V)} {U : Finset (Triple V)}
    (h : Vanishes C U) (a : Triple V → Bool) (b : Site V → ℝ) :
    cellSum C U a b = ∑ x ∈ C, b x := by
  refine Finset.sum_congr rfl ?_
  intro x hx
  have he : phase U a x = 1 := by
    refine Finset.prod_eq_one ?_
    intro t ht
    simp [h x hx t ht, signBit]
  rw [he, one_mul]

/-- With one omitted coefficient switched on, exactly the 111 slice flips. -/
theorem single_triple_slice (t : Triple V) (C : Finset (Site V))
    (p q r : Bool) (h : ∀ x ∈ C, x t.1 = p ∧ x t.2.1 = q ∧ x t.2.2 = r)
    (b : Site V → ℝ) :
    cellSum C {t} (fun _ => true) b =
      (if p && q && r then -(∑ x ∈ C, b x) else ∑ x ∈ C, b x) := by
  have he : cellSum C {t} (fun _ => true) b =
      signBit (p && q && r) * ∑ x ∈ C, b x := by
    unfold cellSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x hx
    obtain ⟨h₁, h₂, h₃⟩ := h x hx
    simp [phase, cubic, h₁, h₂, h₃]
  rw [he]
  cases p && q && r <;> simp [signBit]

/-- The density ratio φᵥ(t-θ)/φ(t), including the case θ=0 and v=1. -/
def tilt (θ v t : ℝ) : ℝ :=
  (1 / Real.sqrt v) * Real.exp ((t ^ 2 - (t - θ) ^ 2 / v) / 2)

theorem tilt_pos (θ t : ℝ) {v : ℝ} (hv : 0 < v) : 0 < tilt θ v t :=
  mul_pos (div_pos zero_lt_one (Real.sqrt_pos.2 hv)) (Real.exp_pos _)

/-- A fully known sum, an even weight on a constant activation pattern,
or unit weight on an unrestricted cell. -/
def Admissible (C : Finset (Site V)) (U : Finset (Triple V)) (θ v : ℝ) : Prop :=
  Vanishes C U ∨ (Frozen C U ∧ θ = 0) ∨ (θ = 0 ∧ v = 1)

section Block

/-- A variable is one of the three controls. -/
def Occurs (u : V) (t : Triple V) : Prop :=
  t.1 = u ∨ t.2.1 = u ∨ t.2.2 = u

/-- A triple hits a center or contains both ends of a selected pair. -/
def Hits (centers : Set V) (a : V) (B : Set V) (t : Triple V) : Prop :=
  (∃ u ∈ centers, Occurs u t) ∨ (Occurs a t ∧ ∃ u ∈ B, Occurs u t)

/-- The retained set A of the one-layer sampler. -/
def Retained (centers : Set V) (a : V) (B : Set V) (x : Site V) : Prop :=
  (∀ u ∈ centers, x u = false) ∧ (∀ u ∈ B, (x a && x u) = false)

theorem cubic_zero {x : Site V} {t : Triple V} {u : V}
    (ht : Occurs u t) (h : x u = false) : cubic x t = false := by
  rcases ht with h₁ | h₂ | h₃ <;> simp [cubic, *]

theorem hits_vanish {centers B : Set V} {a : V} {x : Site V} {t : Triple V}
    (hx : Retained centers a B x) (ht : Hits centers a B t) :
    cubic x t = false := by
  rcases ht with ⟨u, hu, ht⟩ | ⟨ha, u, hu, ht⟩
  · exact cubic_zero ht (hx.1 u hu)
  · have hp := hx.2 u hu
    cases h : x a with
    | false => exact cubic_zero ha h
    | true => exact cubic_zero ht (by simpa [h] using hp)

/-- For a mask of centers, pairs and a block T, every retained slice
x restricted to T = z is admissible. The shift may be nonzero only on
the zero slice. The statement allows any subset of the prescribed omissions. -/
theorem block_admissible {centers B T : Set V} {a : V}
    {C : Finset (Site V)} {U : Finset (Triple V)} {z : Site V} {θ v : ℝ}
    (hu : ∀ t ∈ U, Hits centers a B t ∨ (t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T))
    (hc : ∀ x ∈ C, Retained centers a B x)
    (hz : ∀ x ∈ C, ∀ u ∈ T, x u = z u)
    (hs : θ ≠ 0 → ∀ u ∈ T, z u = false) :
    Admissible C U θ v := by
  by_cases hθ : θ = 0
  · refine Or.inr (Or.inl ⟨?_, hθ⟩)
    by_cases hn : C.Nonempty
    · obtain ⟨y, hy⟩ := hn
      refine ⟨y, ?_⟩
      intro x hx t ht
      rcases hu t ht with h | ⟨h₁, h₂, h₃⟩
      · rw [hits_vanish (hc x hx) h, hits_vanish (hc y hy) h]
      · simp only [cubic, hz x hx _ h₁, hz x hx _ h₂, hz x hx _ h₃,
          hz y hy _ h₁, hz y hy _ h₂, hz y hy _ h₃]
    · exact ⟨z, fun x hx => (hn ⟨x, hx⟩).elim⟩
  · left
    intro x hx t ht
    rcases hu t ht with h | ⟨h₁, _, _⟩
    · exact hits_vanish (hc x hx) h
    · exact cubic_zero (Or.inl rfl) ((hz x hx _ h₁).trans (hs hθ _ h₁))

end Block

theorem tilt_completion {C : Finset (Site V)} {U : Finset (Triple V)}
    {θ v : ℝ} (h : Admissible C U θ v)
    (a a' : Triple V → Bool) (b : Site V → ℝ) :
    tilt θ v (cellSum C U a b) = tilt θ v (cellSum C U a' b) := by
  rcases h with h | ⟨h, rfl⟩ | ⟨rfl, rfl⟩
  · rw [vanishing_signed h, vanishing_signed h]
  · simp only [tilt, sub_zero, frozen_square h]
  · simp [tilt]

/-- A product of the cell weights for output label y. -/
def weight [Fintype I] (C : I → Finset (Site V)) (b : I → Y → Site V → ℝ)
    (θ v : I → ℝ) (T : Finset (Triple V)) (a : Triple V → Bool) (y : Y) : ℝ :=
  ∏ i, tilt (θ i) (v i) (cellSum (C i) T a (b i y))

theorem weight_pos [Fintype I] (C : I → Finset (Site V))
    (b : I → Y → Site V → ℝ) (θ v : I → ℝ) (hv : ∀ i, 0 < v i)
    (T : Finset (Triple V)) (a : Triple V → Bool) (y : Y) :
    0 < weight C b θ v T a y :=
  Finset.prod_pos fun i _ => tilt_pos _ _ (hv i)

section ReadSet

variable [DecidableEq V] {R U : Finset (Triple V)}

/-- Fold the read gates into the fixed factors inside each cell. -/
theorem split_cell (hd : Disjoint U R) (C : Finset (Site V)) (a : Triple V → Bool)
    (b : Site V → ℝ) :
    cellSum C (U ∪ R) a b = cellSum C U a (fun x => phase R a x * b x) := by
  unfold cellSum phase
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.prod_union hd, mul_assoc]

/-- Any two coefficient strings agreeing on all queried positions give
the same output weights, even if they differ on every omitted position. -/
theorem weight_completion [Fintype I] (C : I → Finset (Site V))
    (b : I → Y → Site V → ℝ) (θ v : I → ℝ)
    (hd : Disjoint U R) (hc : ∀ i, Admissible (C i) U (θ i) (v i))
    {a a' : Triple V → Bool} (hr : ∀ t ∈ R, a t = a' t) :
    weight C b θ v (U ∪ R) a = weight C b θ v (U ∪ R) a' := by
  have hp : phase R a = phase R a' := by
    funext x
    refine Finset.prod_congr rfl ?_
    intro t ht
    rw [hr t ht]
  funext y
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [split_cell hd, split_cell hd, hp]
  exact tilt_completion (hc i) _ _ _

end ReadSet

def normalize [Fintype Y] (w : Y → ℝ) (y : Y) : ℝ := w y / ∑ z, w z

theorem normalize_probability [Fintype Y] [Nonempty Y]
    {w : Y → ℝ} (hw : ∀ y, 0 < w y) :
    (∀ y, 0 < normalize w y) ∧ ∑ y, normalize w y = 1 := by
  have hs : 0 < ∑ y, w y := Finset.sum_pos (fun y _ => hw y) Finset.univ_nonempty
  constructor
  · intro y
    exact div_pos (hw y) hs
  · unfold normalize
    rw [← Finset.sum_div, div_self hs.ne']

/-- Exact finite sampling law. In particular the omitted coefficients
can all be replaced by zero without changing any output probability. -/
theorem sampler_completion [DecidableEq V] [Fintype I] [Fintype Y] [Nonempty Y]
    (C : I → Finset (Site V)) (b : I → Y → Site V → ℝ)
    (θ v : I → ℝ) (hv : ∀ i, 0 < v i)
    {U R : Finset (Triple V)} (hd : Disjoint U R)
    (hc : ∀ i, Admissible (C i) U (θ i) (v i))
    {a a' : Triple V → Bool} (hr : ∀ t ∈ R, a t = a' t) :
    normalize (weight C b θ v (U ∪ R) a) = normalize (weight C b θ v (U ∪ R) a') ∧
    (∀ y, 0 < normalize (weight C b θ v (U ∪ R) a) y) ∧
    ∑ y, normalize (weight C b θ v (U ∪ R) a) y = 1 := by
  exact ⟨congrArg normalize (weight_completion C b θ v hd hc hr),
    normalize_probability (weight_pos C b θ v hv _ _)⟩

/-- Exact normalization cost in the label-sampling lemma.
The reference weights ρ can in particular be uniform on all labels. -/
theorem normalization_cost [Fintype Y] (ρ g : Y → ℝ) (hg : ∀ y, 0 ≤ g y)
    {D : ℝ} (hd : D = ∑ y, ρ y * g y) (hp : 0 < D) :
    ∑ y, ρ y * |g y / D - g y| = |1 - D| := by
  have he (y : Y) : |g y / D - g y| = g y * |D⁻¹ - 1| := by
    rw [← abs_of_nonneg (hg y), ← abs_mul, mul_sub, mul_one, div_eq_mul_inv]
    simp [abs_of_nonneg (hg y)]
  calc
    _ = ∑ y, (ρ y * g y) * |D⁻¹ - 1| := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [he, mul_assoc]
    _ = D * |D⁻¹ - 1| := by rw [← Finset.sum_mul, ← hd]
    _ = |1 - D| := by
      calc
        _ = |D * (D⁻¹ - 1)| := by rw [abs_mul, abs_of_pos hp]
        _ = _ := by rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one]

/-- Total variation on a finite label space. -/
def tv [Fintype Y] (P Q : Y → ℝ) : ℝ :=
  (∑ y, |P y - Q y|) / 2

def mixture [Fintype I] (μ : I → ℝ) (Q : I → Y → ℝ) (y : Y) : ℝ :=
  ∑ i, μ i * Q i y

/-- Averaging the conditional laws before taking total variation can only
reduce error relative to averaging the conditional errors. -/
theorem tv_mixture_le [Fintype I] [Fintype Y] (P : Y → ℝ)
    (Q : I → Y → ℝ) (μ : I → ℝ) (hn : ∀ i, 0 ≤ μ i) (hu : ∑ i, μ i = 1) :
    tv P (mixture μ Q) ≤ ∑ i, μ i * tv P (Q i) := by
  unfold tv mixture
  calc
    _ ≤ (∑ y, ∑ i, μ i * |P y - Q i y|) / 2 := by
      apply div_le_div_of_nonneg_right _ (zero_le_two)
      refine Finset.sum_le_sum ?_
      intro y _
      have he : P y - ∑ i, μ i * Q i y = ∑ i, μ i * (P y - Q i y) := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hu, one_mul]
      rw [he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum ?_
      intro i _
      rw [abs_mul, abs_of_nonneg (hn i)]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.mul_sum, mul_div_assoc]

/-- A bounded test gives a TV lower bound for any two finite laws
of equal mass, with no independence hypothesis on the observed label. -/
theorem test_gap_le_tv [Fintype Y] (P Q g : Y → ℝ)
    (hm : ∑ y, P y = ∑ y, Q y) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    (∑ y, g y * P y) - (∑ y, g y * Q y) ≤ tv P Q := by
  have pt (y : Y) :
      (g y * P y - g y * Q y) * 2 ≤ |P y - Q y| + (P y - Q y) := by
    rw [← mul_sub, mul_two]
    by_cases hy : 0 ≤ P y - Q y
    · rw [abs_of_nonneg hy]
      have hl := mul_le_mul_of_nonneg_right (hg y).2 hy
      rw [one_mul] at hl
      exact add_le_add hl hl
    · rw [abs_of_neg (lt_of_not_ge hy), neg_add_cancel]
      have hl := mul_nonpos_of_nonneg_of_nonpos (hg y).1 (le_of_not_ge hy)
      exact add_nonpos hl hl
  apply (le_div_iff₀ zero_lt_two).2
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => pt y)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hm, sub_self, add_zero] at hs
  exact hs

end GP.Cells
