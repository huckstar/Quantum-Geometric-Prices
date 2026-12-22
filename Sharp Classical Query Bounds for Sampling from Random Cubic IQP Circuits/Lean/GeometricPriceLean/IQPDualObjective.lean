import GeometricPriceLean.IQPDualRamp
import GeometricPriceLean.IQPDualDensity

/-! A smooth objective for finite Gaussian mixtures.
The approximation loss is independent of the shift distribution. -/
noncomputable section
namespace GP.DualTest
open MeasureTheory Filter
open scoped Topology
variable {a : ℝ} {f : ℝ → ℝ}

theorem regular (hf : Good f) : Continuous f := by
  obtain ⟨L,hL,h⟩ := hf.2.2.2.1
  have hl : LipschitzWith ⟨L,hL.le⟩ f := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using h
  exact hl.continuous

def grad (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := ramp a (p x - f x)
def objective (a : ℝ) (f : ℝ → ℝ) := ∫ x, phi a (p x - f x)

theorem grad_cont (a : ℝ) (hf : Good f) : Continuous (grad a f) := by
  have hp := regular good_p
  have h := regular hf
  unfold grad ramp
  fun_prop

theorem grad_lip (ha : 0 < a) (hf : Good f) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y, |grad a f x - grad a f y| ≤ L * |x-y| := by
  obtain ⟨L,hL,hl⟩ := hf.2.2.2.1
  obtain ⟨M,hM,hm⟩ := good_p.2.2.2.1
  refine ⟨(M+L)/a,by positivity,fun x y => ?_⟩
  refine (lipschitz ha _ _).trans ?_
  rw [div_mul_eq_mul_div,add_mul,sub_sub_sub_comm]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hm x y) (hl x y))) ha.le

theorem grad_int (a : ℝ) (hf : Good f) {z : ℝ → ℝ} (hz : Good z) :
    Integrable (fun x => grad a f x * z x) :=
  hz.2.1.bdd_mul (grad_cont a hf).aestronglyMeasurable
    ⟨1,fun x => by rw [grad,Real.norm_eq_abs,abs_of_nonneg (range _ _).1]; exact (range _ _).2⟩

theorem phi_int (ha : 0 < a) (hf : Good f) : Integrable (fun x => phi a (p x - f x)) := by
  have hp := regular good_p
  have h := regular hf
  have hc : Continuous (fun x => phi a (p x - f x)) := by unfold phi ramp; fun_prop
  refine good_p.2.1.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (phi_nonneg ha _)]
  exact phi_le ha (good_p.1 x) (hf.1 x)

theorem objective_nonneg (ha : 0 < a) (f : ℝ → ℝ) : 0 ≤ objective a f :=
  integral_nonneg (fun _ => phi_nonneg ha _)

theorem objective_le (ha : 0 < a) (hf : Good f) :
    objective a f ≤ (∫ x, grad a f x * p x) - ∫ x, grad a f x * f x := by
  have hp := grad_int a hf good_p
  have hq := grad_int a hf hf
  rw [← integral_sub hp hq]
  apply integral_mono (phi_int ha hf) (hp.sub hq)
  intro x
  simp only [Pi.sub_apply,← mul_sub]
  exact phi_lin ha _

theorem cap_limit {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ (∫ x, min (p x) a) ≤ η := by
  have h : Tendsto (fun n : ℕ => ∫ x, min (p x) ((n:ℝ) + 1)⁻¹) atTop
      (𝓝 (∫ _x : ℝ, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence p ?_ good_p.2.1 ?_ ?_
    · exact fun _ => ((regular good_p).min continuous_const).aestronglyMeasurable
    · exact fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (good_p.1 x) (by positivity))]
        exact min_le_left _ _
    · refine ae_of_all _ fun x => ?_
      have hh : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      simpa only [min_eq_right (good_p.1 x)] using
        (tendsto_const_nhds (x := p x)).min hh
  rw [integral_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hη)).exists
  exact ⟨_,by positivity,hn.le⟩

theorem objective_lower (ha : 0 < a) (hf : Class f) :
    Variation.deltaQuarter Target.law ≤ objective a f + ∫ x, min (p x) a := by
  have hi : Integrable (fun x => min (p x) a) := by
    refine good_p.2.1.mono' ((regular good_p).min continuous_const).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (good_p.1 x) ha.le)]
    exact min_le_left _ _
  unfold objective
  rw [← integral_add (phi_int ha hf.1) hi]
  exact (delta_bound hf).trans (integral_mono (positive_integrable good_p.2.1 hf.1.2.1)
    ((phi_int ha hf.1).add hi) (fun x => cap_error ha (good_p.1 x) (hf.1.1 x)))

theorem derivative_bound (ha : 0 < a) (hf : Good f) {z : ℝ → ℝ} (hz : Good z) (t : ℝ)
    (hm : Good (fun x => (1-t)*f x + t*z x)) :
    objective a (fun x => (1-t)*f x + t*z x) ≤ objective a f +
    t * ((∫ x, grad a f x * f x) - ∫ x, grad a f x * z x) + 5*t^2/a*(1+1) := by
  have h₁ := phi_int ha hf
  have h₂ := ((grad_int a hf hf).sub (grad_int a hf hz)).const_mul t
  have h₃ := (hf.2.1.add hz.2.1).const_mul (5*t^2/a)
  refine (integral_mono (phi_int ha hm) ((h₁.add h₂).add h₃)
    (fun x => step ha (hf.1 x) (hf.2.2.2.2 x) (hz.1 x) (hz.2.2.2.2 x) (p x))).trans_eq ?_
  have h₁₂ := h₁.add h₂
  simp only [Pi.add_apply,Pi.sub_apply] at h₁₂ h₂ h₃ ⊢
  erw [integral_add h₁₂ h₃,integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    integral_sub (grad_int a hf hf) (grad_int a hf hz),integral_add hf.2.1 hz.2.1,
    hf.2.2.1,hz.2.2.1]
  rfl

end GP.DualTest
