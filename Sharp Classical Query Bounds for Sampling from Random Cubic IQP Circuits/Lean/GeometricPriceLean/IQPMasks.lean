import GeometricPriceLean.IQPCells
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Finite moment bounds for random-mask sampling

X, Y and J are respectively the input, label and mask spaces. All
averages are uniform. The output distribution first normalizes the
weights at fixed input and mask, then averages over masks. The estimates
distinguish coincident labels in the normalization argument from
intersecting masks in the comparison at the same label.
-/

noncomputable section

namespace GP.Masks

open GP.Cells Filter Real
open scoped BigOperators

variable {X Y J : Type*} [Fintype X] [Fintype Y] [Fintype J]

/-- Uniform mean of the weights at fixed mask and input. -/
def denom (g : J → X → Y → ℝ) (i : J) (x : X) : ℝ := 𝔼 y, g i x y

/-- The actual conditional output law, averaged over mask placement. -/
def law (g : J → X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  𝔼 i, normalize (g i x) y

def discrepancy (g : J → X → Y → ℝ) (F : X → Y → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, |(Fintype.card Y : ℝ) * law g x y - F x y|

/-- The argument uses one-sided estimates. In the Gaussian comparison
s is the second moment of the regression function, and O i j may be
zero for disjoint masks. The term bad i y z pays for label pairs on
which the comparison does not yield independent cell vectors. -/
structure Moments (g : J → X → Y → ℝ) (F : X → Y → ℝ)
    (bad : J → Y → Y → ℝ) (O : J → J → ℝ) (s ε : ℝ) : Prop where
  pos : ∀ i x y, 0 < g i x y
  first : ∀ i y, 1 - ε ≤ 𝔼 x, g i x y
  labels : ∀ i y z, (𝔼 x, g i x y * g i x z) ≤ 1 + bad i y z + ε
  masks : ∀ i j, (𝔼 x, 𝔼 y, g i x y * g j x y) ≤ s + O i j + ε
  cross : ∀ i, s - ε ≤ 𝔼 x, 𝔼 y, g i x y * F x y
  target : (𝔼 x, 𝔼 y, F x y ^ 2) ≤ s + ε

section Averages

theorem exchange {W : Type*} [Fintype W] (f : W → X → J → Y → ℝ) :
    (𝔼 w, 𝔼 x, 𝔼 j, 𝔼 y, f w x j y) =
      𝔼 j, 𝔼 y, 𝔼 w, 𝔼 x, f w x j y := by
  calc
    _ = 𝔼 w, 𝔼 j, 𝔼 x, 𝔼 y, f w x j y := by
      exact congrArg (Finset.expect Finset.univ)
        (funext fun w => Finset.expect_comm _ _ (fun x j => 𝔼 y, f w x j y))
    _ = 𝔼 j, 𝔼 w, 𝔼 y, 𝔼 x, f w x j y := by
      rw [Finset.expect_comm]
      simp_rw [Finset.expect_comm (s := (Finset.univ : Finset X))
        (t := (Finset.univ : Finset Y))]
    _ = _ := by
      exact congrArg (Finset.expect Finset.univ)
        (funext fun j => Finset.expect_comm _ _ (fun w y => 𝔼 x, f w x j y))

theorem center_square [Nonempty J] (f : J → ℝ) (z : ℝ) :
    ((𝔼 i, f i) - z) ^ 2 =
      𝔼 i, 𝔼 j, (f i * f j - f i * z - f j * z + z ^ 2) := by
  simp_rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, ← Finset.expect_mul, Fintype.expect_const]
  ring

theorem mean_abs_le [Nonempty X] [Nonempty Y] (f : X → Y → ℝ) :
    (𝔼 x, 𝔼 y, |f x y|) ≤ √(𝔼 x, 𝔼 y, f x y ^ 2) := by
  apply le_sqrt_of_sq_le
  have h := Finset.expect_mul_sq_le_sq_mul_sq
    ((Finset.univ : Finset X) ×ˢ (Finset.univ : Finset Y))
    (fun p => |f p.1 p.2|) (fun _ => (1 : ℝ))
  simpa only [Finset.expect_product, mul_one, one_pow, sq_abs, Fintype.expect_const] using h

end Averages

section Estimates

variable [Nonempty X] [Nonempty Y] [Nonempty J]
variable {g : J → X → Y → ℝ} {F : X → Y → ℝ}
  {bad : J → Y → Y → ℝ} {O : J → J → ℝ} {s ε : ℝ}

omit [Fintype X] [Nonempty X] in
theorem law_probability (g : J → X → Y → ℝ) (pos : ∀ i x y, 0 < g i x y) (x : X) :
    (∀ y, 0 < law g x y) ∧ ∑ y, law g x y = 1 := by
  constructor
  · intro y
    exact Finset.expect_pos (fun i _ => (normalize_probability (pos i x)).1 y)
      Finset.univ_nonempty
  · unfold law
    rw [← Finset.expect_sum_comm]
    simp_rw [fun i => (normalize_probability (pos i x)).2, Fintype.expect_const]

omit [Fintype X] [Fintype J] [Nonempty X] [Nonempty J] in
theorem normalize_l1 (g : J → X → Y → ℝ) (pos : ∀ i x y, 0 < g i x y) (i : J) (x : X) :
    (𝔼 y, |(Fintype.card Y : ℝ) * normalize (g i x) y - g i x y|) = |denom g i x - 1| := by
  have hd : 0 < denom g i x := Finset.expect_pos (fun y _ => pos i x y) Finset.univ_nonempty
  have he (y : Y) : (Fintype.card Y : ℝ) * normalize (g i x) y = g i x y / denom g i x := by
    rw [denom, Finset.expect_eq_sum_div_card, Finset.card_univ, normalize,
      div_div_eq_mul_div, mul_comm, div_mul_eq_mul_div]
  have ha (f : Y → ℝ) :
      (𝔼 y, f y) = ∑ y, (Fintype.card Y : ℝ)⁻¹ * f y := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  rw [ha, abs_sub_comm (denom g i x)]
  exact normalization_cost _ _ (fun y => (pos i x y).le) (ha _) hd

omit [Fintype J] [Nonempty J] in
theorem denom_variance (h : Moments g F bad O s ε) (i : J) :
    (𝔼 x, (denom g i x - 1) ^ 2) ≤ (𝔼 y, 𝔼 z, bad i y z) + 3*ε := by
  unfold denom
  simp_rw [center_square, mul_one, one_pow]
  rw [Finset.expect_comm]
  have hp (y : Y) : (𝔼 x, 𝔼 z, (g i x y * g i x z - g i x y - g i x z + 1)) ≤
      𝔼 z, (bad i y z + 3*ε) := by
    rw [Finset.expect_comm]
    refine Finset.expect_le_expect ?_
    intro z _
    simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const]
    linarith only [h.first i y, h.first i z, h.labels i y z]
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun y _ => hp y)
  simpa only [Finset.expect_add_distrib, Fintype.expect_const] using ht

omit [Nonempty X] [Nonempty Y] in
theorem mask_variance (h : Moments g F bad O s ε) :
    (𝔼 x, 𝔼 y, ((𝔼 i, g i x y) - F x y) ^ 2) ≤ (𝔼 i, 𝔼 j, O i j) + 4*ε := by
  simp_rw [center_square]
  rw [exchange]
  have hp (i j : J) :
      (𝔼 x, 𝔼 y, (g i x y * g j x y - g i x y * F x y - g j x y * F x y + F x y ^ 2))
        ≤ O i j + 4*ε := by
    simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib]
    linarith only [h.masks i j, h.cross i, h.cross j, h.target]
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun i _ =>
    Finset.expect_le_expect (s := Finset.univ) (fun j _ => hp i j))
  simpa only [Finset.expect_add_distrib, Fintype.expect_const] using ht

/-- The mean absolute cost of normalizing each mask is controlled by
the average variance of its denominator. -/
theorem normalization_bound (h : Moments g F bad O s ε) :
    (𝔼 x, 𝔼 y, |(Fintype.card Y : ℝ) * law g x y - 𝔼 i, g i x y|) ≤
      √((𝔼 i, 𝔼 y, 𝔼 z, bad i y z) + 3*ε) := by
  have hx (x : X) :
      (𝔼 y, |(Fintype.card Y : ℝ) * law g x y - 𝔼 i, g i x y|) ≤
      𝔼 i, |denom g i x - 1| := by
    simp_rw [← normalize_l1 g h.pos]
    rw [Finset.expect_comm (s := (Finset.univ : Finset J))]
    refine Finset.expect_le_expect ?_
    intro y _
    rw [law, Finset.mul_expect, ← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine le_trans (Finset.expect_le_expect (fun x _ => hx x)) ?_
  rw [Finset.expect_comm]
  refine le_trans (mean_abs_le (fun i x => denom g i x - 1)) (sqrt_le_sqrt ?_)
  have ht := Finset.expect_le_expect (s := Finset.univ) (fun i _ => denom_variance h i)
  simpa only [Finset.expect_add_distrib, Fintype.expect_const] using ht

/-- The two distinct overlap errors add after taking square roots.
Here ε accounts for the maximum moment-comparison error. -/
theorem label_bound (h : Moments g F bad O s ε) :
    discrepancy g F ≤ √((𝔼 i, 𝔼 y, 𝔼 z, bad i y z) + 3*ε) +
      √((𝔼 i, 𝔼 j, O i j) + 4*ε) := by
  let N : ℝ := Fintype.card Y
  have ht (x : X) (y : Y) :
      |N * law g x y - F x y| ≤
      |N * law g x y - 𝔼 i, g i x y| + |(𝔼 i, g i x y) - F x y| :=
    abs_sub_le _ _ _
  have hle := Finset.expect_le_expect (s := Finset.univ) (fun x _ =>
    Finset.expect_le_expect (s := Finset.univ) (fun y _ => ht x y))
  simp only [Finset.expect_add_distrib] at hle
  exact hle.trans (add_le_add (normalization_bound h)
    ((mean_abs_le (fun x y => (𝔼 i, g i x y) - F x y)).trans
      (sqrt_le_sqrt (mask_variance h))))

end Estimates

section Limits

variable {X Y J : ℕ → Type*} [∀ m, Fintype (X m)] [∀ m, Fintype (Y m)] [∀ m, Fintype (J m)]
    [∀ m, Nonempty (X m)] [∀ m, Nonempty (Y m)] [∀ m, Nonempty (J m)]

/-- The input, label and mask spaces may all grow with m. The conclusion
is the mean L¹ error in the scaled probabilities on the original labels. -/
theorem label_convergence
    {g : ∀ m, J m → X m → Y m → ℝ} {F : ∀ m, X m → Y m → ℝ}
    {bad : ∀ m, J m → Y m → Y m → ℝ} {O : ∀ m, J m → J m → ℝ}
    {s ε : ℕ → ℝ} (h : ∀ᶠ m in atTop, Moments (g m) (F m) (bad m) (O m) (s m) (ε m))
    (hε : Tendsto ε atTop (nhds 0))
    (hb : Tendsto (fun m => 𝔼 i, 𝔼 y, 𝔼 z, bad m i y z) atTop (nhds 0))
    (ho : Tendsto (fun m => 𝔼 i, 𝔼 j, O m i j) atTop (nhds 0)) :
    Tendsto (fun m => discrepancy (g m) (F m)) atTop (nhds 0) := by
  have ht := (hb.add (hε.const_mul 3)).sqrt.add (ho.add (hε.const_mul 4)).sqrt
  simp only [mul_zero, add_zero, sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall (fun m => Finset.expect_nonneg fun x _ =>
      Finset.expect_nonneg fun y _ => abs_nonneg _)
  · exact h.mono (fun _ hm => label_bound hm)

end Limits

section TV

/-- L¹ cost of replacing a scaled output law by a prescribed score. -/
def distance (Q F : X → Y → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, |(Fintype.card Y : ℝ) * Q x y - F x y|

/-- The comparison under a uniform label, before identifying its
Gaussian limit. -/
def benchmark (P F : X → Y → ℝ) : ℝ := distance P F / 2

theorem mean_tv_eq [Nonempty Y] (P Q : X → Y → ℝ) :
    (𝔼 x, tv (P x) (Q x)) = benchmark P (fun x y => (Fintype.card Y : ℝ) * Q x y) := by
  have hn : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold benchmark distance
  rw [Finset.expect_div]
  refine Finset.expect_congr rfl ?_
  intro x _
  rw [tv, Fintype.expect_eq_sum_div_card]
  simp only [← mul_sub, abs_mul, abs_of_pos hn, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ hn.ne']

theorem tv_transfer [Nonempty Y] (P Q F : X → Y → ℝ) :
    |(𝔼 x, tv (P x) (Q x)) - benchmark P F| ≤ distance Q F / 2 := by
  rw [mean_tv_eq]
  unfold benchmark distance
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ zero_le_two
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro x _
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro y _
  refine (abs_abs_sub_abs_le _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

def mix (μ : J → ℝ) (Q : J → X → Y → ℝ) (x : X) (y : Y) :=
  ∑ j, μ j * Q j x y

/-- A fixed mixture is compared to the mixture of the target scores
before taking absolute values. -/
theorem mix_bound (μ : J → ℝ) (hn : ∀ j, 0 ≤ μ j) (Q F : J → X → Y → ℝ) :
    distance (mix μ Q) (mix μ F) ≤ ∑ j, μ j * distance (Q j) (F j) := by
  unfold distance mix
  simp_rw [Finset.mul_expect, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect ?_
  intro x _
  refine Finset.expect_le_expect ?_
  intro y _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (hn j)]

end TV

section TVLimits

variable {A B : ℕ → Type*} [∀ m, Fintype (A m)] [∀ m, Fintype (B m)]

/-- Any limiting comparison for the ideal score transfers to the
actual total variation of the output law. -/
theorem tv_convergence [∀ m, Nonempty (B m)]
    {P Q F : ∀ m, A m → B m → ℝ} {L : ℝ}
    (h : Tendsto (fun m => distance (Q m) (F m)) atTop (nhds 0))
    (hb : Tendsto (fun m => benchmark (P m) (F m)) atTop (nhds L)) :
    Tendsto (fun m => 𝔼 x, tv (P m x) (Q m x)) atTop (nhds L) := by
  have h₁ := hb.sub (h.div_const 2)
  have h₂ := hb.add (h.div_const 2)
  simp only [zero_div, sub_zero, add_zero] at h₁ h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · exact Eventually.of_forall fun m =>
      sub_le_comm.mp (abs_sub_le_iff.mp (tv_transfer (P m) (Q m) (F m))).2
  · exact Eventually.of_forall fun m => by
      have hh := (abs_sub_le_iff.mp (tv_transfer (P m) (Q m) (F m))).1
      linarith only [hh]

theorem mix_convergence (μ : J → ℝ) (hn : ∀ j, 0 ≤ μ j)
    (Q F : ∀ m, J → A m → B m → ℝ)
    (h : ∀ j, Tendsto (fun m => distance (Q m j) (F m j)) atTop (nhds 0)) :
    Tendsto (fun m => distance (mix μ (Q m)) (mix μ (F m))) atTop (nhds 0) := by
  have ht := tendsto_finset_sum (s := Finset.univ) (fun j _ => (h j).const_mul (μ j))
  simp only [mul_zero, Finset.sum_const_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_
    (Eventually.of_forall fun m => mix_bound μ hn (Q m) (F m))
  exact Eventually.of_forall (fun _ => Finset.expect_nonneg fun _ _ =>
    Finset.expect_nonneg fun _ _ => abs_nonneg _)

end TVLimits
end GP.Masks
