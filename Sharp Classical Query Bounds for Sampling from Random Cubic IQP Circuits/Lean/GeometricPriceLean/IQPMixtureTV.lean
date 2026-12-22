import GeometricPriceLean.IQPMixture
import GeometricPriceLean.IQPSingle
import GeometricPriceLean.IQPMasks

/-!
# Transferring one-sided mixture approximation to label TV

The total variation is the integral of the positive error. Outside the
approximation interval the fourth moment pays for the whole target mass.
-/

noncomputable section
namespace GP.Mixture
open GP.Cubic GP.Paths Finset Filter
open scoped NNReal BigOperators

variable {m : ℕ}

private theorem score_mean {P : Tape m → Site m → ℝ} (hP : ∀ X, ∑ y, P X y = 1)
    (X : Tape m) : (𝔼 y, Fixed.score P X y) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fixed.score, ← Finset.mul_sum, hP, mul_one]
  exact div_self (by positivity)

private theorem positive_error {P Q F : Tape m → Site m → ℝ}
    (hP : ∀ X, ∑ y, P X y = 1) (hQ : ∀ X, ∑ y, Q X y = 1)
    {ε k : ℝ} (he : 0 ≤ ε) (hk : 0 ≤ k)
    (h : ∀ X y, Fixed.score P X y - F X y ≤ ε + k * Fixed.score P X y ^ 2) :
    (𝔼 X, Cells.tv (P X) (Q X)) ≤ ε + k * Fixed.secondMoment P + Masks.distance Q F := by
  have hp (X : Tape m) (y : Site m) :
      |Fixed.score P X y - Fixed.score Q X y| ≤
      2 * (ε + k * Fixed.score P X y ^ 2 + |Fixed.score Q X y - F X y|) +
        (Fixed.score Q X y - Fixed.score P X y) := by
    rw [abs_le]
    have ha := abs_nonneg (Fixed.score Q X y - F X y)
    constructor
    · linarith only [he, mul_nonneg hk (sq_nonneg (Fixed.score P X y)),ha]
    · linarith only [h X y, neg_le_abs (Fixed.score Q X y - F X y)]
  have hle := expect_le_expect (s := univ) fun X _ =>
    expect_le_expect (s := univ) fun y _ => hp X y
  simp only [expect_add_distrib, expect_sub_distrib, ← Finset.mul_expect,
    score_mean hQ,score_mean hP,sub_self,add_zero,Fintype.expect_const] at hle
  rw [Masks.mean_tv_eq, Masks.benchmark, div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact hle

/-- The approximation parameters depend only on the target error. -/
theorem tv {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (w c : Fin n → ℝ) (v : ℝ≥0), 0 < v ∧ (∀ i, 0 ≤ w i) ∧
    (∑ i, w i) = 1 ∧ ∀ᶠ m : ℕ in atTop,
    ∀ (a : Site m → Bit) (Q : Fin n → Tape m → Site m → ℝ),
    (∀ i X, ∑ y, Q i X y = 1) → (∀ i X y, 0 ≤ Q i X y) →
    (∀ i, Masks.distance (Q i) (fun X y => bump (c i) v (Single.amp a X y)) ≤ δ/2) →
    (𝔼 X, Cells.tv (Single.law a X) (Masks.mix w Q X)) ≤ δ := by
  let B := Real.sqrt (16/δ)
  have hB : 0 < B := by unfold B; positivity
  have he : 0 < δ/4 := by positivity
  obtain ⟨n,w,c,v,hv,hw,hn,happrox⟩ := approx hB he
  refine ⟨n,w,c,v,hv,hw,hn,?_⟩
  filter_upwards [Single.root_grows.eventually (eventually_ge_atTop 16)] with m hm
  intro a Q hQ _ hdist
  let F := fun i X y => bump (c i) v (Single.amp a X y)
  have hmix : Masks.distance (Masks.mix w Q) (Masks.mix w F) ≤ δ/2 := by
    refine (Masks.mix_bound w hw Q F).trans ?_
    have hsum := Finset.sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hdist i) (hw i)
    rw [← sum_mul, hn, one_mul] at hsum
    exact hsum
  have hprob (X) : ∑ y, Masks.mix w Q X y = 1 := by
    unfold Masks.mix
    rw [sum_comm]
    simp only [← Finset.mul_sum, hQ, mul_one, hn]
  have hbound (X y) : Fixed.score (Single.law a) X y - Masks.mix w F X y ≤
      δ/4 + (δ/16) * Fixed.score (Single.law a) X y ^ 2 := by
    rw [Fixed.score,Single.law,mul_div_cancel₀ _ (by positivity)]
    by_cases hx : |Single.amp a X y| ≤ B
    · have htest : Single.amp a X y ^ 2 - δ/4 ≤ Masks.mix w F X y := happrox _ hx
      exact (sub_le_comm.mp htest).trans (le_add_of_nonneg_right (by positivity))
    have hb : 16/δ ≤ Single.amp a X y ^ 2 := by
      have h := pow_le_pow_left₀ hB.le (not_le.mp hx).le 2
      rwa [sq_abs, show B^2 = 16/δ from Real.sq_sqrt (by positivity)] at h
    have hl : 1 ≤ (δ/16) * Single.amp a X y ^ 2 := by
      linarith only [(div_le_iff₀ hd).mp hb]
    have hp : 0 ≤ Masks.mix w F X y := sum_nonneg fun i _ =>
      mul_nonneg (hw i) (bump_pos _ _ _).le
    linarith only [hd,hp,mul_le_mul_of_nonneg_right hl (sq_nonneg (Single.amp a X y))]
  have he' : Single.err m ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))
  have hmom : Fixed.secondMoment (Single.law a) ≤ 4 := by
    linarith only [Single.fourth a hm,he']
  refine (positive_error (fun X => (Single.normalized a X).2) hprob he.le
    (by positivity) hbound).trans ?_
  linarith only [hmix,mul_le_mul_of_nonneg_left hmom hd.le]

end GP.Mixture
