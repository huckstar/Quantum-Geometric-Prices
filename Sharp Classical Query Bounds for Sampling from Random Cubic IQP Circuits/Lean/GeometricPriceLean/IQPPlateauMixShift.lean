import GeometricPriceLean.IQPDualDensity
import GeometricPriceLean.IQPPlateauBase

/-!
# Shift continuity on every measurable event

Two equal-variance Gaussian densities cross at the midpoint of their
means. The discrepancy of an arbitrary measurable event is bounded by
the discrepancy of the half-line cut there. Translation reduces this to
the mass of one bounded interval under a centered Gaussian.
-/

noncomputable section
namespace GP.Plateau
open MeasureTheory ProbabilityTheory GP.DualTest Set
open scoped NNReal ENNReal

def shifted (S : Set ℝ) (c : ℝ) := (gaussianReal c (1/4)).real S

theorem shifted_eq (S : Set ℝ) (c : ℝ) : shifted S c = ∫ x in S, q c x := by
  rw [shifted,Measure.real,gaussianReal_apply_eq_integral _ (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  rfl

private theorem compare_q {x c d : ℝ} (h : (x-c)^2 ≤ (x-d)^2) : q d x ≤ q c x := by
  unfold q gaussianPDFReal
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)))
    (by positivity)

private theorem halfline (S : Set ℝ) (hs : MeasurableSet S) {c d : ℝ} (h : c ≤ d) :
    shifted S c - shifted S d ≤ shifted (Iic ((c+d)/2)) c - shifted (Iic ((c+d)/2)) d := by
  let A := Iic ((c+d)/2)
  have hi := (good_q c).2.1.sub (good_q d).2.1
  have hdiff (T : Set ℝ) (ht : MeasurableSet T) :
      shifted T c - shifted T d = ∫ x, T.indicator (q c - q d) x := by
    rw [shifted_eq, shifted_eq, ← integral_sub (good_q c).2.1.integrableOn
      (good_q d).2.1.integrableOn, integral_indicator ht]
    rfl
  rw [hdiff S hs,hdiff A measurableSet_Iic]
  refine integral_mono (hi.indicator hs) (hi.indicator measurableSet_Iic) fun x => ?_
  by_cases hx : x ∈ A
  · have hx' : x ≤ (c+d)/2 := hx
    have hl : q d x ≤ q c x := compare_q (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx')])
    rw [indicator_of_mem hx]
    by_cases hS : x ∈ S
    · rw [indicator_of_mem hS]
    · rw [indicator_of_not_mem hS]
      exact sub_nonneg.mpr hl
  · have hx' : (c+d)/2 ≤ x := (not_le.mp hx).le
    have hl : q c x ≤ q d x := compare_q (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx')])
    rw [indicator_of_not_mem hx]
    by_cases hS : x ∈ S
    · rw [indicator_of_mem hS]
      exact sub_nonpos.mpr hl
    · rw [indicator_of_not_mem hS]

private theorem translate (z c : ℝ) :
    shifted (Iic z) c = shifted (Iic (z-c)) 0 := by
  have he : (gaussianReal 0 (1/4)).map (fun x => c + x) = gaussianReal c (1/4) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [shifted,shifted,← he, Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic,
    preimage_const_add_Iic]
  rfl

private theorem halfline_cost (z : ℝ) {c d : ℝ} (h : c ≤ d) :
    shifted (Iic z) c - shifted (Iic z) d ≤ 10 * (d-c) := by
  have hl : z-d ≤ z-c := sub_le_sub_left h z
  rw [translate z c,translate z d,← Iic_union_Ioc_eq_Iic hl,shifted,shifted,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,add_sub_cancel_left,
    ← shifted,shifted_eq]
  have hi : IntegrableOn (fun _ : ℝ => (10:ℝ)) (Ioc (z-d) (z-c)) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  refine (setIntegral_mono (good_q 0).2.1.integrableOn hi (good_q 0).2.2.2.2).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hl),smul_eq_mul]
  ring

private theorem shifted_le (S : Set ℝ) (hs : MeasurableSet S) {c d : ℝ} (h : c ≤ d) :
    |shifted S c - shifted S d| ≤ 10 * |c-d| := by
  rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,abs_sub_le_iff]
  refine ⟨(halfline S hs h).trans (halfline_cost _ h),?_⟩
  have hc := (halfline Sᶜ hs.compl h).trans (halfline_cost _ h)
  unfold shifted at *
  rw [measureReal_compl hs,measureReal_compl hs,measureReal_univ_eq_one,
    measureReal_univ_eq_one] at hc
  linarith only [hc]

theorem shifted_lipschitz {S : Set ℝ} (hs : MeasurableSet S) (c d : ℝ) :
    |shifted S c - shifted S d| ≤ 10 * |c-d| := by
  rcases le_total c d with h|h
  · exact shifted_le S hs h
  · rw [abs_sub_comm,abs_sub_comm c]
    exact shifted_le S hs h

theorem shifted_measurable {S : Set ℝ} (hs : MeasurableSet S) : Measurable (shifted S) := by
  have hl : LipschitzWith 10 (shifted S) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro c d
    simpa only [Real.dist_eq,NNReal.coe_ofNat] using shifted_lipschitz hs c d
  exact hl.continuous.measurable

end GP.Plateau
