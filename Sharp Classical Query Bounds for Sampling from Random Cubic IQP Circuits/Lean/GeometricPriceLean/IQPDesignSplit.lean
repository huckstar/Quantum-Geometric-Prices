import GeometricPriceLean.IQPOrthoLaw
import GeometricPriceLean.IQPDesignRidge

/-! Selecting an arbitrary deterministic subset of coordinates from an
independent copy preserves the standard product Gaussian measure. -/
noncomputable section
namespace GP.Design
open GP.Pisier GP.Reference GP.Smoothing GP.Characteristic
open MeasureTheory Complex
open scoped BigOperators

variable {ι : Type} [Fintype ι] (s : ι → Prop) [DecidablePred s]

def stitch (z : Vec ι × Vec ι) (i : ι) : ℝ := if s i then z.1 i else z.2 i

omit [Fintype ι] in
theorem continuous_stitch : Continuous (stitch s) := by
  apply continuous_pi
  intro i
  by_cases hi : s i
  · simp only [stitch,if_pos hi]
    fun_prop
  · simp only [stitch,if_neg hi]
    fun_prop

theorem stitch_law :
    ((standard ι).prod (standard ι)).map (stitch s) = standard ι := by
  have hc := continuous_stitch s
  haveI : IsProbabilityMeasure (((standard ι).prod (standard ι)).map (stitch s)) :=
    isProbabilityMeasure_map hc.aemeasurable
  apply law_ext
  intro w
  let w₁ (i) := if s i then w i else 0
  let w₂ (i) := if s i then 0 else w i
  have h (z : Vec ι × Vec ι) :
      (∑ i, w i * stitch s z i) = (∑ i, w₁ i * z.1 i) + ∑ i, w₂ i * z.2 i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s i <;> simp [stitch, w₁, w₂, hi]
  have hp : (∑ i, w₁ i ^ 2) + ∑ i, w₂ i ^ 2 = ∑ i, w i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : s i <;> simp [w₁,w₂,hi]
  have htr : transform (((standard ι).prod (standard ι)).map (stitch s)) w =
      transform (standard ι) w₁ * transform (standard ι) w₂ := by
    unfold transform
    rw [integral_map hc.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    simp_rw [h,ofReal_add,add_mul,Complex.exp_add]
    rw [integral_prod_mul (fun x : Vec ι => Complex.exp (((∑ i, w₁ i * x i : ℝ) : ℂ) * I))
      (fun y : Vec ι => Complex.exp (((∑ i, w₂ i * y i : ℝ) : ℂ) * I))]
  rw [htr, standard_transform, standard_transform, standard_transform, ← hp]
  simp [normalCF,← Complex.exp_add,add_div,add_comm]

theorem stitch_probability (S : Set (Vec ι)) (hs : MeasurableSet S) {r : ℝ}
    (hr : 0 ≤ r)
    (hb : ∀ y : Vec ι, (standard ι).real {x | stitch s (x,y) ∈ S} ≤ r) :
    (standard ι).real S ≤ r := by
  have hm := (continuous_stitch s).measurable
  refine ENNReal.toReal_le_of_le_ofReal hr ?_
  rw [← stitch_law s, Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal r) ?_).trans_eq (by simp)
  intro y
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr (hb y)

end GP.Design
