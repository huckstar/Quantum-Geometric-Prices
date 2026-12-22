import GeometricPriceLean.IQPPlateauRead
import GeometricPriceLean.IQPPlateauAnalysis

/-!
# From a scalar overlap and a label discrepancy to mean TV

The comparison score is unconstrained. Normalization is needed only for
the ideal law and the actual output probabilities of the finite sampler.
-/

noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Paths GP.Adaptive GP.Single Finset
open scoped Classical BigOperators
variable {m : ℕ}

private theorem pointwise (p q u : ℝ) :
    |p-q| ≤ p + q - 2 * min p u + 2 * |q-u| := by
  rw [abs_le]
  constructor
  · linarith only [min_le_left p u,abs_nonneg (q-u)]
  · linarith only [min_le_right p u,neg_le_abs (q-u)]

private theorem scaled_mean {P : Tape m → Site m → ℝ} (h : ∀ X, ∑ y, P X y = 1)
    (X : Tape m) : (𝔼 y, Fixed.score P X y) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fixed.score, ← Finset.mul_sum,h,mul_one]
  exact div_self (by positivity)

theorem tv_bound (a : Site m → Bit) (s : Sharp.Sampler m) (g : ℝ → ℝ) :
    Sharp.error a s ≤ 1 - (𝔼 X, 𝔼 y, min ((amp a X y)^2) (F g (amp a X y))) +
      (letI := s.inst; Masks.distance (Lower.law s.μ s.t) (fun X y => F g (amp a X y))) := by
  letI := s.inst
  let P := Single.law a
  let Q := Lower.law s.μ s.t
  let T := fun X y => F g (amp a X y)
  have hp : ∀ X, ∑ y, P X y = 1 := fun X => (Single.normalized a X).2
  have hq : ∀ X, ∑ y, Q X y = 1 := Lower.law_sum _ s.total _
  have hle := expect_le_expect (s := univ) fun X _ =>
    expect_le_expect (s := univ) fun y _ =>
      pointwise (Fixed.score P X y) (Fixed.score Q X y) (T X y)
  simp only [expect_add_distrib,expect_sub_distrib,← Finset.mul_expect,
    scaled_mean hp,scaled_mean hq,Fintype.expect_const] at hle
  have hsq (X y) : Fixed.score P X y = (amp a X y)^2 := by
    rw [Fixed.score, show P = Single.law a from rfl, Single.law, mul_div_cancel₀ _ (by positivity)]
  have hs : (𝔼 X, 𝔼 y, |Fixed.score P X y - Fixed.score Q X y|) / 2 ≤
      1 - (𝔼 X, 𝔼 y, min (Fixed.score P X y) (T X y)) +
      (𝔼 X, 𝔼 y, |Fixed.score Q X y - T X y|) := by
    linarith only [hle]
  change (𝔼 X, Cells.tv (P X) (Q X)) ≤
    1 - (𝔼 X, 𝔼 y, min ((amp a X y)^2) (T X y)) + Masks.distance Q T
  simp_rw [Masks.mean_tv_eq, ← hsq]
  exact hs

end GP.Plateau
