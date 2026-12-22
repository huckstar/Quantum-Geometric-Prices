import GeometricPriceLean.IQPPlateauTiltKernel

/-!
# Approximating any shift law on bounded Lipschitz tests

Regularization makes all tents bounded and strictly positive. The width
and regularization are chosen before the test is supplied. No bounded
support assumption on the shift distribution is needed.
-/
noncomputable section
namespace GP.Plateau
open MeasureTheory ProbabilityTheory
namespace Tent
variable {r w : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]

def mix (r w x : ℝ) := ∫ c, ratio r w c x ∂ν

theorem mix_pos (hr : 0 < r) (hw : 0 < w) (x : ℝ) : 0 < mix ν r w x := by
  rw [mix,integral_pos_iff_support_of_nonneg
    (fun c => (ratio_pos hr hw c x).le) (ratio_left ν hr hw x)]
  rw [Set.eq_univ_of_forall (s:=Function.support fun c => ratio r w c x)
    (fun c => (ratio_pos hr hw c x).ne'),measure_univ]
  exact zero_lt_one

theorem swap (hr : 0 < r) (hw : 0 < w) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ c, 0 ≤ f c ∧ f c ≤ 1) :
    (∫ x, mix ν r w x * f (α*x) ∂gaussianReal 0 1) =
      ∫ c, (∫ x, ratio r w c x * f (α*x) ∂gaussianReal 0 1) ∂ν := by
  rw [integral_integral_swap (prod_int ν hr hw hm hf)]
  simp only [mix,integral_mul_const]

theorem mix_tilt (hr : 0 < r) (hw : 0 < w) : Tilt (mix ν r w) := by
  refine ⟨mix_pos ν hr hw,?_,⟨max ((r+w)/w) (α/w),?_,?_,?_⟩⟩
  · have h := swap ν hr hw (f:=fun _ => 1) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
    simpa only [mul_one,ratio_total hr hw,integral_const,measureReal_univ_eq_one,one_smul] using h
  · exact (div_pos (add_pos hr hw) hw).trans_le (le_max_left _ _)
  · intro x
    refine le_trans (integral_mono (ratio_left ν hr hw x) (integrable_const ((r+w)/w))
      (fun c => (ratio_bound hr hw c x).2)) ?_
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      (le_max_left ((r+w)/w) (α/w))
  · intro x y
    refine (difference (ratio_left ν hr hw x) (ratio_left ν hr hw y)
      (fun c => ratio_lip hr hw c x y)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

theorem lower (hr : 0 < r) (hw : 0 < w) {f : ℝ → ℝ} (hm : Measurable f)
    (hf : ∀ c, 0 ≤ f c ∧ f c ≤ 1)
    (hl : ∀ c d, |f c - f d| ≤ 10 * |c-d|) :
    (∫ c, f c ∂ν) - 10*r - (∫ c, toll r w c ∂ν) ≤
      ∫ x, mix ν r w x * f (α*x) ∂gaussianReal 0 1 := by
  have hi : Integrable f ν := bounded_integrable hm hf
  have ht : Integrable (toll r w) ν := bounded_integrable (toll_cont hr hw).measurable (toll_bound hr hw)
  have h := integral_mono ((hi.sub (integrable_const (10*r))).sub ht)
    (prod_int ν hr hw hm hf).integral_prod_left (fun c => ratio_test hr hw c hm hf hl)
  rw [swap ν hr hw hm hf]
  simp only [Pi.sub_apply] at h
  erw [integral_sub (hi.sub (integrable_const (10*r))) ht, integral_sub hi (integrable_const (10*r)),
    integral_const,measureReal_univ_eq_one,one_smul] at h
  exact h

end Tent

theorem tilt_exists (ν : Measure ℝ) [IsProbabilityMeasure ν] {ε : ℝ} (he : 0 < ε) :
    ∃ g, Tilt g ∧ ∀ f : ℝ → ℝ, Measurable f → (∀ c, 0 ≤ f c ∧ f c ≤ 1) →
      (∀ c d, |f c - f d| ≤ 10 * |c-d|) →
      (∫ c, f c ∂ν) - ε ≤ ∫ x, g x * f (α*x) ∂gaussianReal 0 1 := by
  have hr : 0 < ε/20 := by positivity
  obtain ⟨w,hw,ht⟩ := Tent.toll_small ν hr (show 0 < ε/2 by positivity)
  refine ⟨Tent.mix ν (ε/20) w,Tent.mix_tilt ν hr hw,?_⟩
  intro f hm hf hl
  exact le_trans (by linarith only [ht]) (Tent.lower ν hr hw hm hf hl)

end GP.Plateau
