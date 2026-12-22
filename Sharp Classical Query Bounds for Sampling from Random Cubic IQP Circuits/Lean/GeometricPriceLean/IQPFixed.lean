import GeometricPriceLean.IQPDimension
import GeometricPriceLean.IQPCells
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The common-kernel test for linear sketches

Averaging over the submodule gives the exact conditional average on a
coset. Sampling a uniform input samples its coset uniformly because each
coset has the same cardinality. The corrected test compensates for the
sampler's freedom to choose labels atypical under the uniform label law.
-/

namespace GP.Fixed

open GP.Cells Filter Asymptotics
open scoped BigOperators

noncomputable section
variable {E Y : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [Fintype Y] (U : Submodule (ZMod 2) E) [Fintype U]

/-- Uniform expectation on the affine coset x + U. -/
def coset (f : E → ℝ) (x : E) : ℝ := 𝔼 b : U, f (x + b.val)

omit [Fintype E] in
/-- Translating a representative by any element of the kernel has
no effect on the conditional average. -/
theorem coset_shift (f : E → ℝ) (x : E) (b : U) :
    coset U f (x + b.val) = coset U f x := by
  unfold coset
  refine Fintype.expect_equiv (Equiv.addLeft b) _ _ ?_
  intro z
  change f (x + b.val + z.val) = f (x + ↑(b + z))
  rw [Submodule.coe_add, add_assoc]

/-- Averaging a product against an invariant factor allows conditioning
its other factor on the coset. -/
theorem conditional_product (f g : E → ℝ)
    (hg : ∀ x (b : U), g (x + b.val) = g x) :
    (𝔼 x, coset U f x * g x) = 𝔼 x, f x * g x := by
  simp_rw [coset, Finset.expect_mul]
  rw [Finset.expect_comm]
  conv => rhs; rw [← Fintype.expect_const (ι := U) (𝔼 x, f x * g x)]
  refine Finset.expect_congr rfl ?_
  intro b _
  refine Fintype.expect_equiv (Equiv.addRight b.val) _ _ ?_
  intro x
  change f (x + b.val) * g x = f (x + b.val) * g (x + b.val)
  rw [hg]

/-- The variance identity for two inputs drawn in the same coset.
The center p can be an asymptotic reference probability. -/
theorem coset_square (f : E → ℝ) (p : ℝ) :
    (𝔼 x, (coset U f x - p)^2) =
    𝔼 b : U, 𝔼 x, (f x - p) * (f (x + b.val) - p) := by
  have hh := conditional_product U (fun x => f x - p) (fun x => coset U f x - p)
    (fun x b => by simp only [coset_shift])
  have hc (x : E) : coset U (fun a => f a - p) x = coset U f x - p := by
    simp only [coset, Finset.expect_sub_distrib, Fintype.expect_const]
  simp only [hc, ← sq] at hh
  rw [hh, Finset.expect_comm]
  refine Finset.expect_congr rfl ?_
  intro x _
  rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const]
  rfl

/-- Density relative to a uniform output label. -/
def score (P : E → Y → ℝ) (x : E) (y : Y) : ℝ := Fintype.card Y * P x y

def hit (P : E → Y → ℝ) (x : E) (y : Y) : ℝ :=
  if score P x y ≤ 1 then 1 else 0

def rate (P : E → Y → ℝ) (x : E) (y : Y) : ℝ :=
  coset U (fun z => hit P z y) x

def variance (P : E → Y → ℝ) (p : ℝ) : ℝ :=
  𝔼 x, 𝔼 y, (rate U P x y - p)^2

def pairScore (P : E → Y → ℝ) (p : ℝ) (b : E) : ℝ :=
  𝔼 x, 𝔼 y, (hit P x y - p) * (hit P (x+b) y - p)

/-- The mean squared deviation equals the average shifted covariance.
This is an identity on the finite input space before any Gaussian limit. -/
theorem variance_identity (P : E → Y → ℝ) (p : ℝ) :
    variance U P p = 𝔼 b : U, pairScore P p b.val := by
  unfold variance rate pairScore
  rw [Finset.expect_comm]
  simp_rw [coset_square]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl ?_
  intro b _
  exact Finset.expect_comm _ _ _

/-- A bound for each shifted pair can be averaged uniformly over the kernel. -/
theorem variance_bound (P : E → Y → ℝ) {p ε : ℝ} (ρ : U → ℝ)
    (hpair : ∀ b : U, pairScore P p b.val ≤ p * (1-p) * ρ b ^ 2 + ε) :
    variance U P p ≤ p * (1-p) * (𝔼 b : U, ρ b ^ 2) + ε := by
  rw [variance_identity]
  refine (Finset.expect_le_expect (s := Finset.univ) (fun b _ => hpair b)).trans_eq ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.mul_expect]

def adjust (p r : ℝ) : ℝ := if r < p then (p-r) / (1-r) else 0

theorem adjust_range {p : ℝ} (hp : p < 1) (r : ℝ) :
    0 ≤ adjust p r ∧ adjust p r ≤ 1 ∧ adjust p r ≤ |r-p| / (1-p) := by
  unfold adjust
  have hp' : 0 < 1-p := sub_pos.mpr hp
  split
  · rename_i h
    have hr := sub_pos.mpr (h.trans hp)
    have hd := sub_pos.mpr h
    refine ⟨(div_pos hd hr).le, (div_le_iff₀ hr).mpr (by linarith), ?_⟩
    rw [abs_of_neg (sub_neg.mpr h), neg_sub]
    exact div_le_div_of_nonneg_left hd.le hp' (by linarith)
  · exact ⟨le_rfl, zero_le_one, div_nonneg (abs_nonneg _) hp'.le⟩

theorem adjust_correct {p : ℝ} (hp : p < 1) (r : ℝ) :
    r + (1-r) * adjust p r = max r p := by
  unfold adjust
  split
  · rename_i h
    rw [max_eq_right h.le, mul_div_cancel₀ _ (sub_pos.mpr (h.trans hp)).ne']
    ring
  · rename_i h
    rw [max_eq_left (le_of_not_gt h), mul_zero, add_zero]

def test (P : E → Y → ℝ) (p : ℝ) (x : E) (y : Y) : ℝ :=
  hit P x y + (1-hit P x y) * adjust p (rate U P x y)

omit [Fintype E] in
theorem test_range (P : E → Y → ℝ) {p : ℝ} (hp : p < 1) (x : E) (y : Y) :
    0 ≤ test U P p x y ∧ test U P p x y ≤ 1 := by
  have hh := adjust_range hp (rate U P x y)
  unfold test hit
  split
  · simp
  · simpa only [sub_zero, one_mul, zero_add] using And.intro hh.1 hh.2.1

omit [Fintype E] in
/-- The correction accepts with conditional probability at least p
for every label on every coset, including atypical labels. -/
theorem test_average (P : E → Y → ℝ) {p : ℝ} (hp : p < 1) (x : E) (y : Y) :
    coset U (fun z => test U P p z y) x = max (rate U P x y) p := by
  have hinv (b : U) : rate U P (x + b.val) y = rate U P x y := coset_shift U _ _ _
  rw [← adjust_correct hp]
  unfold coset test
  simp_rw [hinv, Finset.expect_add_distrib, ← Finset.expect_mul, Finset.expect_sub_distrib,
    Fintype.expect_const]
  rfl

/-- An arbitrary randomized output distribution constant on cosets
has test acceptance at least p. No cap on individual probabilities is used. -/
theorem sampler_acceptance (P Q : E → Y → ℝ) {p : ℝ} (hp : p < 1)
    (hQ : ∀ x y, 0 ≤ Q x y) (nQ : ∀ x, ∑ y, Q x y = 1)
    (fixedQ : ∀ x b, b ∈ U → Q (x+b) = Q x) :
    p ≤ 𝔼 x, ∑ y, test U P p x y * Q x y := by
  have hprod (y : Y) :
      (𝔼 x, test U P p x y * Q x y) = 𝔼 x, max (rate U P x y) p * Q x y := by
    have hc := conditional_product U (fun z => test U P p z y) (fun z => Q z y)
      (fun x b => congrFun (fixedQ x b.val b.property) y)
    simp_rw [test_average U P hp] at hc
    exact hc.symm
  rw [Finset.expect_sum_comm]
  simp_rw [hprod]
  rw [← Finset.expect_sum_comm]
  refine Finset.le_expect Finset.univ_nonempty ?_
  intro x _
  calc
    p = ∑ y, p * Q x y := by rw [← Finset.mul_sum, nQ, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (le_max_right _ _) (hQ x y)

def secondMoment (P : E → Y → ℝ) : ℝ := 𝔼 x, 𝔼 y, score P x y ^ 2

def original (P : E → Y → ℝ) : ℝ := 𝔼 x, ∑ y, hit P x y * P x y

/-- Cauchy–Schwarz under independent uniform input and label. -/
theorem penalty_bound (P : E → Y → ℝ) (p : ℝ) :
    (𝔼 x, ∑ y, |rate U P x y - p| * P x y) ≤
      Real.sqrt (secondMoment P * variance U P p) := by
  have hs := Finset.expect_mul_sq_le_sq_mul_sq
    ((Finset.univ : Finset E) ×ˢ (Finset.univ : Finset Y))
    (fun t => score P t.1 t.2) (fun t => |rate U P t.1 t.2 - p|)
  simp only [Finset.expect_product, sq_abs] at hs
  have heq (x : E) :
      (𝔼 y, score P x y * |rate U P x y - p|) = ∑ y, |rate U P x y - p| * P x y := by
    rw [← Fintype.card_mul_expect, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro y _
    unfold score
    ring
  simp_rw [heq] at hs
  exact Real.le_sqrt_of_sq_le hs

/-- The extra acceptance under the ideal law is controlled by a fourth
amplitude moment and a uniform-label mean squared deviation. -/
theorem ideal_acceptance (P : E → Y → ℝ) {p : ℝ} (hp : p < 1)
    (hP : ∀ x y, 0 ≤ P x y) :
    (𝔼 x, ∑ y, test U P p x y * P x y) ≤ original P +
      Real.sqrt (secondMoment P * variance U P p) / (1-p) := by
  apply le_trans _ (add_le_add_left
    (div_le_div_of_nonneg_right (penalty_bound U P p) (sub_nonneg.mpr hp.le)) _)
  unfold original
  rw [Finset.expect_div, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect ?_
  intro x _
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro y _
  have hh := adjust_range hp (rate U P x y)
  have hh' : 0 ≤ hit P x y := by unfold hit; split <;> simp
  rw [test, add_mul]
  refine add_le_add le_rfl ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hh.1 (sub_le_self _ hh')).trans hh.2.2) (hP x y)

/-- A finite TV lower bound for a common sketch, before any asymptotics. -/
theorem test_bound (P Q : E → Y → ℝ) {p : ℝ} (hp : p < 1)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y)
    (nP : ∀ x, ∑ y, P x y = 1) (nQ : ∀ x, ∑ y, Q x y = 1)
    (fixedQ : ∀ x b, b ∈ U → Q (x+b) = Q x) :
    p - original P - Real.sqrt (secondMoment P * variance U P p) / (1-p) ≤
      𝔼 x, tv (P x) (Q x) := by
  have htv := Finset.expect_le_expect (s := Finset.univ)
    (fun x _ => test_gap_le_tv (Q x) (P x) (test U P p x)
      ((nQ x).trans (nP x).symm) (test_range U P hp x))
  have heq (x : E) : tv (Q x) (P x) = tv (P x) (Q x) := by
    unfold tv
    simp_rw [abs_sub_comm (Q x _) (P x _)]
  simp only [heq, Finset.expect_sub_distrib] at htv
  refine le_trans ?_ htv
  rw [sub_sub]
  exact sub_le_sub (sampler_acceptance U P Q hp hQ nQ fixedQ) (ideal_acceptance U P hp hP)

/-- A uniform error term, where ε simultaneously bounds the two moment
errors and the error in the reference event under the ideal law. -/
def remainder (p ε : ℝ) := ε + Real.sqrt (5 * ε) / (1-p)

theorem remainder_tendsto (p : ℝ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun m => remainder p (ε m)) atTop (nhds 0) := by
  have h := hε.add (((hε.const_mul 5).sqrt).div_const (1-p))
  simpa only [remainder, mul_zero, Real.sqrt_zero, zero_div, add_zero] using h

private theorem sqrt_penalty {p t ε A V : ℝ}
    (hp0 : 0 < p) (hp : p < 1) (ht : 0 ≤ t) (ht1 : t^2 ≤ 1)
    (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hA : A ≤ 3 + ε) (hV0 : 0 ≤ V) (hV : V ≤ p * (1-p) * t^2 + ε) :
    Real.sqrt (A * V) / (1-p) ≤ Real.sqrt (3*p/(1-p)) * t + Real.sqrt (5 * ε) / (1-p) := by
  have hp' := sub_pos.mpr hp
  have hv' : p * (1-p) * t^2 ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ hp.le hp'.le (by linarith)) (sq_nonneg _) ht1
  have hh : A * V ≤ 3 * (p * (1-p) * t^2) + 5 * ε := by
    apply le_trans (mul_le_mul hA hV hV0 (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hv' he, mul_le_mul_of_nonneg_left he1 he]
  let k := Real.sqrt (3*p/(1-p)) * t
  have hk : 0 ≤ k := by unfold k; positivity
  have heq : (k * (1-p))^2 = 3 * (p * (1-p) * t^2) := by
    unfold k
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [div_le_iff₀ hp', add_mul, div_mul_cancel₀ _ hp'.ne']
  change Real.sqrt (A * V) ≤ k * (1-p) + Real.sqrt (5 * ε)
  have hnn : 0 ≤ k * (1-p) + Real.sqrt (5 * ε) := by positivity
  apply le_of_sq_le_sq _ hnn
  have hov : 0 ≤ k * (1-p) * Real.sqrt (5 * ε) := by positivity
  by_cases hprod : 0 ≤ A * V
  · rw [Real.sq_sqrt hprod, add_sq, heq, Real.sq_sqrt (by positivity)]
    linarith only [hh, hov]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hprod), zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

private theorem half_power (d : ℕ) (w : ℝ) :
    ((7/8 : ℝ) ^ ((d : ℝ) / (2*w)))^2 = (7/8 : ℝ) ^ ((d : ℝ) / w) := by
  rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 7/8)]
  congr 1
  rw [div_mul_eq_div_div_swap]
  ring


/-- Fixed-kernel inequality with the manuscript's prefactor and an
explicit remainder. The remaining hypotheses are the two-input covariance
estimate, the kernel bias estimate, the fourth moment bound, and the
ideal-law reference-event estimate. These are independent of Q. -/
theorem fixed_bound (P Q : E → Y → ℝ) {p τ ε : ℝ} {m : ℕ}
    (hp0 : 0 < p) (hp : p < 1) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y)
    (nP : ∀ x, ∑ y, P x y = 1) (nQ : ∀ x, ∑ y, Q x y = 1)
    (fixedQ : ∀ x b, b ∈ U → Q (x+b) = Q x)
    (ρ : U → ℝ)
    (hpair : ∀ b : U, pairScore P p b.val ≤ p * (1-p) * ρ b ^ 2 + ε)
    (hbias : (𝔼 b : U, ρ b ^ 2) ≤ (7/8 : ℝ)^((Module.finrank (ZMod 2) U : ℝ) / width m))
    (hfour : secondMoment P ≤ 3 + ε) (hideal : original P ≤ p - τ + ε) :
    τ - Real.sqrt (3*p/(1-p)) * (7 / 8 : ℝ) ^
      ((Module.finrank (ZMod 2) U : ℝ) / (2 * width m)) - remainder p ε ≤
        𝔼 x, tv (P x) (Q x) := by
  let d := Module.finrank (ZMod 2) U
  let t := (7 / 8 : ℝ) ^ ((d : ℝ) / (2 * width m))
  have hw : 0 ≤ width m := by unfold width; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t^2 ≤ 1 := by
    unfold t
    rw [half_power]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hv : 0 ≤ variance U P p :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hh : variance U P p ≤ p * (1-p) * t^2 + ε := by
    unfold t
    rw [half_power]
    exact (variance_bound U P ρ hpair).trans
      (add_le_add (mul_le_mul_of_nonneg_left hbias (mul_nonneg hp0.le (sub_nonneg.mpr hp.le)))
        le_rfl)
  have hpen := sqrt_penalty hp0 hp ht ht1 he he1 hfour hv hh
  refine le_trans ?_ (test_bound U P Q hp hP hQ nP nQ fixedQ)
  unfold remainder
  unfold t d at hpen
  linarith only [hpen, hideal]

end
end GP.Fixed
