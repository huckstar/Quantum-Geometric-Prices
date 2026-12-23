import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite spectral reduction. The averaging argument uses pointwise polynomial
inequalities, so no real integrals or asymptotic constants occur.
-/
open scoped BigOperators
namespace GP.Nonlinear
noncomputable section

variable {α β A U Z : Type*} [Fintype α] [Fintype β] [Fintype A] [Fintype U] [Fintype Z]

def uavg (f : α → ℝ) : ℝ := (∑ x, f x) / (Fintype.card α : ℝ)

lemma uavg_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : uavg f ≤ uavg g := by
  unfold uavg
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i))
  positivity

lemma uavg_congr {f g : α → ℝ} (h : ∀ i, f i = g i) : uavg f = uavg g :=
  congrArg uavg (funext h)

lemma uavg_add (f g : α → ℝ) :
    uavg (fun x => f x + g x) = uavg f + uavg g := by
  simp only [uavg, Finset.sum_add_distrib, add_div]

lemma uavg_sub (f g : α → ℝ) :
    uavg (fun x => f x - g x) = uavg f - uavg g := by
  simp only [uavg, Finset.sum_sub_distrib, sub_div]

lemma uavg_mul (c : ℝ) (f : α → ℝ) :
    uavg (fun x => c * f x) = c * uavg f := by
  simp only [uavg, ← Finset.mul_sum, mul_div_assoc]

lemma uavg_div (f : α → ℝ) (c : ℝ) :
    uavg (fun x => f x / c) = uavg f / c := by
  simp only [uavg, div_eq_mul_inv, ← Finset.sum_mul]
  ring

lemma uavg_const [Nonempty α] (c : ℝ) : uavg (fun _ : α => c) = c := by
  have ht : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [uavg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ ht]

lemma uavg_prod (f : α × β → ℝ) :
    uavg f = uavg (fun a => uavg (fun b => f (a,b))) := by
  unfold uavg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

lemma uavg_ind [DecidableEq α] (s : Finset α) :
    uavg (fun a => if a ∈ s then (1:ℝ) else 0) =
      (s.card : ℝ) / (Fintype.card α : ℝ) := by
  simp [uavg, ← Finset.sum_filter]

lemma uavg_sq_le [Nonempty α] (f : α → ℝ) :
    (uavg f)^2 ≤ uavg (fun x => f x ^ 2) := by
  have h : uavg (fun x => 2 * uavg f * f x - (uavg f)^2) ≤
      uavg (fun x => f x ^ 2) :=
    uavg_mono fun x => by nlinarith only [sq_nonneg (f x - uavg f)]
  rw [uavg_sub, uavg_mul, uavg_const] at h
  nlinarith only [h]

lemma cubic_control (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 + y^2 ≤ 2 * (x*y) + 10 * |x-y| + (x^3 + y^3)/40 := by
  have h1 : |x-y| ^ 3 ≤ x^3 + y^3 := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have h2 : -(x-y) ≤ y := by linarith
      have h3 : 0 ≤ -(x-y) := by linarith
      exact le_trans (pow_le_pow_left₀ h3 h2 3) (le_add_of_nonneg_left (pow_nonneg hx 3))
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_trans (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self x hy) 3)
        (le_add_of_nonneg_right (pow_nonneg hy 3))
  have h2 := mul_nonneg (abs_nonneg (x-y)) (sq_nonneg (|x-y| - 20))
  nlinarith only [h1, h2, sq_abs (x-y)]

/-- Pairwise TV at most 0.04 forces density overlap at least 2.1. -/
theorem spectral_overlap (W V : α → ℝ)
    (hw : ∀ i, 0 ≤ W i) (hv : ∀ i, 0 ≤ V i)
    (hw2 : 29/10 ≤ uavg (fun i => W i ^ 2))
    (hv2 : 29/10 ≤ uavg (fun i => V i ^ 2))
    (hw3 : uavg (fun i => W i ^ 3) ≤ 16)
    (hv3 : uavg (fun i => V i ^ 3) ≤ 16)
    (htv : uavg (fun i => |W i - V i|) ≤ 2/25) :
    21/10 ≤ uavg (fun i => W i * V i) := by
  have h := uavg_mono (fun i => cubic_control (W i) (V i) (hw i) (hv i))
  simp only [uavg_add, uavg_mul, uavg_div] at h
  linarith only [h, hw2, hv2, hw3, hv3, htv]

/-- Drop an exceptional set using a pointwise version of Cauchy–Schwarz. -/
theorem truncate_product [DecidableEq β] (S T : β → ℝ) (bad : Finset β)
    (hs : 11/10 ≤ uavg S) (hs2 : uavg (fun i => S i ^ 2) ≤ 600)
    (hbad : (bad.card : ℝ) / Fintype.card β ≤ 1/60000)
    (hmask : ∀ i, T i = if i ∈ bad then 0 else S i) :
    1 ≤ uavg T ∧ uavg (fun i => T i ^ 2) ≤ 600 := by
  have h : uavg S ≤ uavg (fun i => T i + (S i)^2 / 12000 + 3000 *
      (if i ∈ bad then (1:ℝ) else 0)) := by
    apply uavg_mono
    intro i
    rw [hmask]
    split
    · nlinarith only [sq_nonneg (S i - 6000)]
    · nlinarith only [sq_nonneg (S i)]
  rw [uavg_add, uavg_add, uavg_mul, uavg_div, uavg_ind] at h
  constructor
  · linarith only [h, hs, hs2, hbad]
  · apply le_trans _ hs2
    apply uavg_mono
    intro i
    rw [hmask]
    split
    · simpa using sq_nonneg (S i)
    · exact le_rfl


private lemma conditional_heavy [Nonempty Z] [DecidableEq Z] (f : Z → ℝ)
    (s : Finset Z) (hs : ∀ z ∉ s, f z ≤ 1/2) :
    uavg f ≤ 1/2 + uavg (fun z => f z ^ 2) / 2400 +
      600 * ((s.card : ℝ) / Fintype.card Z) := by
  have h : uavg f ≤ uavg (fun z => 1/2 + f z ^ 2 / 2400 +
      600 * (if z ∈ s then (1:ℝ) else 0)) := by
    apply uavg_mono
    intro z
    split
    · nlinarith only [sq_nonneg (f z - 1200)]
    · rename_i hn
      linarith only [hs z hn, sq_nonneg (f z)]
  rwa [uavg_add, uavg_add, uavg_const, uavg_div, uavg_mul, uavg_ind] at h

/-- A global lower bound on large coset averages, localized on directions.
    The exceptional offset fraction need only be bounded by 1/12000. -/
theorem heavy_directions [Nonempty A] [Nonempty Z] [DecidableEq A] [DecidableEq Z]
    (K : A × Z → ℝ) (good : Finset A)
    (hfirst : 1 ≤ uavg K)
    (hsecond : uavg (fun i => K i ^ 2) ≤ 600)
    (hprobe : ∀ a ∉ good, ∃ s : Finset Z, 12000*s.card ≤ Fintype.card Z ∧
      ∀ z ∉ s, K (a,z) ≤ 1/2) :
    Fintype.card A ≤ 3000 * good.card := by
  have hz : (0:ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have ha : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hp : uavg (fun a => uavg (fun z => K (a,z))) ≤
      uavg (fun a => 1/2 + uavg (fun z => K (a,z) ^ 2) / 2400 +
        600 * ((if a ∈ good then (1:ℝ) else 0) + 1/12000)) := by
    apply uavg_mono
    intro a
    suffices h : ∃ s : Finset Z, (s.card : ℝ) / Fintype.card Z ≤
        (if a ∈ good then (1:ℝ) else 0) + 1/12000 ∧ ∀ z ∉ s, K (a,z) ≤ 1/2 by
      obtain ⟨s, hcard, hs⟩ := h
      exact (conditional_heavy (fun z => K (a,z)) s hs).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hcard (by norm_num : (0:ℝ) ≤ 600)) _)
    split
    · refine ⟨Finset.univ, ?_, fun z hn => False.elim (hn (Finset.mem_univ z))⟩
      rw [Finset.card_univ, div_self hz.ne']
      norm_num
    · rename_i hn
      obtain ⟨s, hcard, hs⟩ := hprobe a hn
      refine ⟨s, (div_le_iff₀ hz).mpr ?_, hs⟩
      have hc : 12000 * (s.card : ℝ) ≤ Fintype.card Z := by exact_mod_cast hcard
      linarith
  rw [uavg_add, uavg_add, uavg_const, uavg_div, uavg_mul, uavg_add, uavg_ind,
      uavg_const] at hp
  rw [uavg_prod] at hfirst hsecond
  have h : 1/3000 ≤ (good.card : ℝ) / Fintype.card A := by
    linarith only [hp, hfirst, hsecond]
  have hc : (Fintype.card A : ℝ) ≤ 3000 * (good.card : ℝ) := by
    linarith only [(le_div_iff₀ ha).mp h]
  exact_mod_cast hc

/-- The coset average of the truncated autocorrelation product. -/
def coreMean (T : (A × Z) × U → ℝ) (az : A × Z) : ℝ :=
  uavg (fun u => T (az,u))

/-- Sections 4 and 10. S is the product of the two derivative sums with
    the origin set to zero, T is the further truncation to admissible shifts. -/
theorem spectral_many [Nonempty A] [Nonempty Z] [Nonempty U]
    [DecidableEq A] [DecidableEq Z] [DecidableEq U]
    (W V : α → ℝ) (S T : (A × Z) × U → ℝ)
    (bad : Finset ((A × Z) × U)) (good : Finset A)
    (hw : ∀ i, 0 ≤ W i) (hv : ∀ i, 0 ≤ V i)
    (hw2 : 29/10 ≤ uavg (fun i => W i ^ 2))
    (hv2 : 29/10 ≤ uavg (fun i => V i ^ 2))
    (hw3 : uavg (fun i => W i ^ 3) ≤ 16)
    (hv3 : uavg (fun i => V i ^ 3) ≤ 16)
    (htv : uavg (fun i => |W i - V i|) ≤ 2/25)
    (hparseval : uavg S = uavg (fun i => W i * V i) - 1)
    (hs2 : uavg (fun i => S i ^ 2) ≤ 600)
    (hbad : (bad.card : ℝ) / Fintype.card ((A × Z) × U) ≤ 1/60000)
    (hmask : ∀ i, T i = if i ∈ bad then 0 else S i)
    (hprobe : ∀ a ∉ good, ∃ s : Finset Z, 12000*s.card ≤ Fintype.card Z ∧
      ∀ z ∉ s, coreMean T (a,z) ≤ 1/2) :
    Fintype.card A ≤ 3000 * good.card := by
  have h := spectral_overlap W V hw hv hw2 hv2 hw3 hv3 htv
  have hs : 11/10 ≤ uavg S := by linarith only [h, hparseval]
  obtain ⟨ht, ht2⟩ := truncate_product S T bad hs hs2 hbad hmask
  rw [uavg_prod] at ht ht2
  refine heavy_directions (coreMean T) good ht ?_ hprobe
  exact le_trans (uavg_mono fun az => uavg_sq_le (fun u => T (az,u))) ht2

end
end GP.Nonlinear

