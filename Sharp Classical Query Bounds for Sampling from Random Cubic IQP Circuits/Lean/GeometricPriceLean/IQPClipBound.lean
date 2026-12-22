import GeometricPriceLean.IQPLower
import GeometricPriceLean.IQPSingle

/-! The loss from clipping is controlled by the fourth moment of
the amplitudes against uniform inputs and labels. -/

noncomputable section
namespace GP.Lower
open GP.Cubic GP.Paths GP.Adaptive
open scoped BigOperators

theorem penalty_eq {E Y I : Type} [Fintype E] [Fintype Y] [Nonempty E] [Nonempty Y]
    (P : E → Y → ℝ) (ok : I → E → Y → Prop) :
    penalty P ok / Fintype.card E =
      Real.sqrt (Fixed.secondMoment P * (𝔼 X, 𝔼 y, miss ok X y)) := by
  have hc : (0:ℝ) < Fintype.card E := by positivity
  have hy : (0:ℝ) < Fintype.card Y := by positivity
  have hP : 0 ≤ ∑ x, ∑ y, P x y^2 := by positivity
  rw [penalty, ← Real.sqrt_mul hP, ← Real.sqrt_sq hc.le, ← Real.sqrt_div
    (mul_nonneg hP (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
      unfold miss; split <;> simp))))]
  congr 1
  simp only [Fixed.secondMoment, Fixed.score, Fintype.expect_eq_sum_div_card, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_div]
  field_simp
  ring

theorem comparison_error {m : ℕ} {I Ω : Type} [Fintype Ω] (a : Site m → Bit)
    (hs : 16 ≤ Single.root m) {g : Tape m → Site m → ℝ}
    {ok : I → Tape m → Site m → Prop} {U : I → Finset (Tape m)} {B : ℝ}
    (c : Comparison g ok U B) (μ : Ω → ℝ) (hμ : ∀ r, 0 ≤ μ r) (hm : ∑ r, μ r = 1)
    (t : Ω → Strategy Bit (Tape m) (Site m)) (cover : ∀ r, Covers U (t r))
    {δ : ℝ} (hmiss : (𝔼 X, 𝔼 y, miss ok X y) ≤ δ) :
    (𝔼 X, ∑ y, g X y * Single.law a X y) - 2*Real.sqrt δ - B ≤
      𝔼 X, Cells.tv (Single.law a X) (law μ t X) := by
  have h4 : Fixed.secondMoment (Single.law a) ≤ 4 := by
    have he : Single.err m ≤ 1 := Real.exp_le_one_iff.mpr (by
      have h : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
      linarith)
    linarith only [Single.fourth a hs,he]
  have hn : 0 ≤ (𝔼 X, 𝔼 y, miss ok X y) := by
    exact Finset.expect_nonneg (fun _ _ => Finset.expect_nonneg (fun _ _ => by
      unfold miss; split <;> simp))
  have hh := adaptive_common_test c μ hμ hm t cover (Single.law a)
    (fun x => (Single.normalized a x).2) (fun x => (Single.normalized a x).1)
  rw [penalty_eq] at hh
  have he := Real.sqrt_le_sqrt (mul_le_mul h4 hmiss hn (by norm_num))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq zero_le_two]] at he
  simp only [Fintype.expect_eq_sum_div_card]
  exact le_trans (sub_le_sub_right (sub_le_sub_left he _) _) hh

end GP.Lower

