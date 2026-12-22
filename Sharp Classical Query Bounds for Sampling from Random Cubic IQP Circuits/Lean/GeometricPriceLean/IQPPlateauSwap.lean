import GeometricPriceLean.IQPPlateauBase
import GeometricPriceLean.IQPOrthoLaw
import GeometricPriceLean.IQPQuarter

/-! Reversibility of the two correlated Gaussian scores at the quarter plateau. -/
noncomputable section
namespace GP.Plateau
open MeasureTheory ProbabilityTheory GP.Pisier GP.Smoothing GP.Reference
private abbrev Vec2 := Fin 2 → ℝ
private def pair (z : Vec2) : Vec2 := ![z 0,α*z 0 + z 1/2]
private def back (z : Vec2) : Vec2 := ![α*z 0 + z 1/2,z 0]

private theorem cp : Continuous pair := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [pair] <;> fun_prop
private theorem cb : Continuous back := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [back] <;> fun_prop

private theorem symmLaw :
    (standard (Fin 2)).map pair = (standard (Fin 2)).map back := by
  haveI := isProbabilityMeasure_map (μ := standard (Fin 2)) cp.measurable.aemeasurable
  haveI := isProbabilityMeasure_map (μ := standard (Fin 2)) cb.measurable.aemeasurable
  apply law_ext
  intro w
  let u : Vec2 := ![w 0 + w 1 * α, w 1/2]
  let v : Vec2 := ![w 1 + w 0 * α, w 0/2]
  have h₁ (x : Vec2) : ∑ i, w i * pair x i = ∑ i, u i * x i := by
    simp [u,pair,Fin.sum_univ_two]; ring
  have h₂ (x : Vec2) : ∑ i, w i * back x i = ∑ i, v i * x i := by
    simp [v,back,Fin.sum_univ_two]; ring
  have h₃ : ∑ i, u i ^ 2 = ∑ i, v i ^ 2 := by
    simp [u,v,Fin.sum_univ_two]
    have ha : α^2 = 3/4 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [ha]
    ring
  unfold transform
  rw [integral_map cp.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map cb.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp_rw [h₁,h₂]
  exact (standard_transform u).trans ((congrArg GP.Characteristic.normalCF h₃).trans
    (standard_transform v).symm)

private theorem product (u : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry u))
    (L : ℝ) (h : ∀ x y, |u x y| ≤ L) :
    (∫ z, u (z 0) (z 1) ∂standard (Fin 2)) =
    ∫ x, ∫ y, u x y ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
  have hi : Integrable (Function.uncurry u) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const L).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact h _ _)
  exact ((measurePreserving_finTwoArrow (gaussianReal 0 1)).integral_comp'
    (Function.uncurry u)).trans (integral_prod _ hi)

theorem swap (g : ℝ → ℝ) (hg : Tilt g) (S : Set ℝ) (hs : MeasurableSet S) :
    (∫ z in S, F g z ∂gaussianReal 0 1) =
    ∫ x, g x * (gaussianReal (α*x) (1/4)).real S ∂gaussianReal 0 1 := by
  obtain ⟨L,hL,hb,hl⟩ := hg.2.2
  have hgc : Continuous g := by
    have h : LipschitzWith ⟨L,hL.le⟩ g := by
      rw [lipschitzWith_iff_dist_le_mul]; simpa only [Real.dist_eq] using hl
    exact h.continuous
  let f := fun z : Vec2 => S.indicator (fun _ => g (z 1)) (z 0)
  have hf : Measurable f := by
    have e : f = ((fun z : Vec2 => z 0) ⁻¹' S).indicator (fun z => g (z 1)) := by
      funext z
      have h : z ∈ (fun z : Vec2 => z 0) ⁻¹' S ↔ z 0 ∈ S := Iff.rfl
      simp only [f,Set.indicator]
      split <;> split <;> first | rfl | tauto
    rw [e]
    exact (hgc.measurable.comp (measurable_pi_apply 1)).indicator (hs.preimage (measurable_pi_apply 0))
  have hh (z) : |f z| ≤ L := by
    unfold f
    by_cases h : z 0 ∈ S
    · rw [Set.indicator_of_mem h,abs_of_pos (hg.1 _)]
      exact hb _
    · simpa [h] using hL.le
  have aux (T : Vec2 → Vec2) (hc : Continuous T) :
      (∫ z, f z ∂(standard (Fin 2)).map T) =
      ∫ x, ∫ y, f (T ![x,y]) ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
    rw [integral_map hc.measurable.aemeasurable hf.aestronglyMeasurable]
    have h₀ : Continuous (fun p : ℝ × ℝ => (![p.1,p.2] : Vec2)) := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    refine Eq.trans ?_ (product (fun x y => f (T ![x,y])) (hf.comp (hc.comp h₀).measurable) L (fun x y => hh _))
    apply integral_congr_ae
    filter_upwards with x
    have hvec : (![x 0,x 1] : Vec2) = x := by funext i; fin_cases i <;> rfl
    rw [hvec]
  have eq := (aux pair cp).symm.trans ((congrArg (fun μ => ∫ z, f z ∂μ) symmLaw).trans (aux back cb))
  rw [← integral_indicator hs]
  refine Eq.trans ?_ (eq.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [f,pair,hx,F]
  · apply integral_congr_ae
    filter_upwards with x
    have he : (∫ y, f (back ![x,y]) ∂gaussianReal 0 1) =
        ∫ y, S.indicator (fun _ => g x) y ∂gaussianReal (α*x) (1/4) := by
      rw [← Quarter.scaled_law,integral_map (Continuous.aemeasurable (by fun_prop))
        ((measurable_const.indicator hs).aestronglyMeasurable)]
      have hr : Real.sqrt (1/4) = 1/2 := by
        rw [show (1:ℝ)/4 = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
      simp_rw [hr]
      simp [f,back,div_eq_mul_inv,mul_comm]
    rw [he,integral_indicator_const _ hs,smul_eq_mul,mul_comm]

end GP.Plateau
