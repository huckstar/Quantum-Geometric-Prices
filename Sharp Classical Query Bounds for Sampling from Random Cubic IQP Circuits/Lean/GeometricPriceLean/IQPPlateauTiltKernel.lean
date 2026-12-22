import GeometricPriceLean.IQPPlateauTiltBase

/-! The normalized tent has bounded height, bounded slope, and a uniform
one-sided integration estimate for the relevant family of tests. -/
noncomputable section
namespace GP.Plateau.Tent
open MeasureTheory ProbabilityTheory
variable {r w : ℝ}

theorem ratio_pos (hr : 0 < r) (hw : 0 < w) (c x : ℝ) : 0 < ratio r w c x :=
  div_pos (add_pos_of_nonneg_of_pos (bound hr c x).1 hw) (add_pos (m_pos hr c) hw)

theorem ratio_bound (hr : 0 < r) (hw : 0 < w) (c x : ℝ) :
    0 ≤ ratio r w c x ∧ ratio r w c x ≤ (r+w)/w :=
  ⟨(ratio_pos hr hw c x).le,div_le_div₀ (add_pos hr hw).le (add_le_add (bound hr c x).2 le_rfl)
    hw (le_add_of_nonneg_left (m_pos hr c).le)⟩

theorem ratio_lip (hr : 0 < r) (hw : 0 < w) (c x y : ℝ) :
    |ratio r w c x - ratio r w c y| ≤ (α/w)*|x-y| := by
  rw [ratio,ratio,← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos (add_pos (m_pos hr c) hw),
    div_mul_eq_mul_div]
  refine div_le_div₀ (mul_nonneg a_pos.le (abs_nonneg _)) ?_ hw
    (le_add_of_nonneg_left (m_pos hr c).le)
  refine (abs_sup_sub_sup_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right, ← mul_sub,abs_mul,abs_of_pos a_pos,abs_sub_comm y]

theorem ratio_cont (hr : 0 < r) (hw : 0 < w) :
    Continuous (Function.uncurry (ratio r w)) := by
  apply Continuous.div (f:=fun p : ℝ × ℝ => tent r p.1 p.2 + w)
    (g:=fun p => mass r p.1 + w) (by unfold tent; fun_prop)
    (((m_cont hr).comp continuous_fst).add continuous_const)
  exact fun p => (add_pos (m_pos hr p.1) hw).ne'

theorem ratio_int (hr : 0 < r) (_hw : 0 < w) (c : ℝ) :
    Integrable (ratio r w c) (gaussianReal 0 1) :=
  ((tent_int hr c).add (integrable_const w)).div_const _

theorem ratio_left (ν : Measure ℝ) [IsProbabilityMeasure ν] (hr : 0 < r) (hw : 0 < w)
    (x : ℝ) : Integrable (fun c => ratio r w c x) ν :=
  bounded_integrable ((ratio_cont hr hw).comp (continuous_id.prodMk continuous_const)).measurable
    (fun c => ratio_bound hr hw c x)

theorem ratio_total (hr : 0 < r) (hw : 0 < w) (c : ℝ) :
    (∫ x, ratio r w c x ∂gaussianReal 0 1) = 1 := by
  simp only [ratio,integral_div,integral_add (tent_int hr c) (integrable_const w)]
  rw [integral_const,measureReal_univ_eq_one,one_smul]
  exact div_self (add_pos (m_pos hr c) hw).ne'

theorem prod_int (ν : Measure ℝ) [IsProbabilityMeasure ν] (hr : 0 < r) (hw : 0 < w)
    {f : ℝ → ℝ} (hm : Measurable f) (hf : ∀ c, 0 ≤ f c ∧ f c ≤ 1) :
    Integrable (Function.uncurry (fun c x => ratio r w c x * f (α*x)))
      (ν.prod (gaussianReal 0 1)) := by
  apply bounded_integrable (L:=(r+w)/w)
  · exact (ratio_cont hr hw).measurable.mul
      (hm.comp (measurable_const.mul measurable_snd))
  · intro p
    exact ⟨mul_nonneg (ratio_bound hr hw _ _).1 (hf _).1,
      (mul_le_of_le_one_right (ratio_bound hr hw _ _).1 (hf _).2).trans (ratio_bound hr hw _ _).2⟩

theorem ratio_test (hr : 0 < r) (hw : 0 < w) (c : ℝ)
    {f : ℝ → ℝ} (hm : Measurable f) (hf : ∀ c, 0 ≤ f c ∧ f c ≤ 1)
    (hl : ∀ c d, |f c - f d| ≤ 10 * |c-d|) :
    f c - 10*r - toll r w c ≤ ∫ x, ratio r w c x * f (α*x) ∂gaussianReal 0 1 := by
  have hi : Integrable (fun x => ratio r w c x * f (α*x)) (gaussianReal 0 1) := by
    refine bounded_integrable (L:=(r+w)/w) ?_ ?_
    · exact (((ratio_cont hr hw).comp (continuous_const.prodMk continuous_id)).measurable).mul
        (hm.comp (measurable_const.mul measurable_id))
    · exact fun x => ⟨mul_nonneg (ratio_bound hr hw _ _).1 (hf _).1,
        (mul_le_of_le_one_right (ratio_bound hr hw _ _).1 (hf _).2).trans (ratio_bound hr hw _ _).2⟩
  have hs (x) : (f c - 10*r)*ratio r w c x - toll r w c ≤ ratio r w c x * f (α*x) := by
    by_cases hx : |α*x-c| ≤ r
    · have hy : f c - 10*r ≤ f (α*x) := by
        have h := (abs_le.mp (hl (α*x) c)).1
        linarith
      rw [mul_comm _ (f (α*x))]
      exact (sub_le_self _ (toll_bound hr hw c).1).trans
        (mul_le_mul_of_nonneg_right hy (ratio_bound hr hw c x).1)
    · have he : ratio r w c x = toll r w c := by
        rw [ratio,tent,max_eq_right (sub_nonpos.mpr (not_le.mp hx).le),zero_add]
        rfl
      rw [he]
      refine le_trans (sub_nonpos.mpr ?_) (mul_nonneg (toll_bound hr hw c).1 (hf _).1)
      exact mul_le_of_le_one_left (toll_bound hr hw c).1 (by linarith only [hr,(hf c).2])
  have h := integral_mono (((ratio_int hr hw c).const_mul (f c-10*r)).sub
    (integrable_const (toll r w c))) hi hs
  simpa only [Pi.sub_apply,integral_sub ((ratio_int hr hw c).const_mul _) (integrable_const _),
    integral_const_mul,ratio_total hr hw,integral_const,measureReal_univ_eq_one,one_smul,mul_one] using h

end GP.Plateau.Tent
