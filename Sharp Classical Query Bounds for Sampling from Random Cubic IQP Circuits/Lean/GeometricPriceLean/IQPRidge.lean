import GeometricPriceLean.IQPRidgeBase
import GeometricPriceLean.IQPMovingAverage
/-! Uniform Gaussian concentration for finite averages of Lipschitz tests on linear forms. -/

noncomputable section
namespace GP.Pisier
open MeasureTheory Finset Real
open scoped BigOperators

variable {ι U : Type} [Fintype ι] [Fintype U] [Nonempty U]
variable (a : U → Vec ι) (c : ℝ) {f d : ℝ → ℝ} {B L : ℝ}

def gradient (d : ℝ → ℝ) (z : Vec ι) (i : ι) :=
  𝔼 u, d (c + ∑ j, a u j * z j) * a u i


omit [Nonempty U] in
theorem gradient_deriv (hf : ∀ x, HasDerivAt f (d x) x) :
    derivative (average a c f) (gradient a c d) := by
  intro z
  let F := fun u : U => fun x : Vec ι => c + ∑ i, a u i * x i
  let V : U → Vec ι →L[ℝ] ℝ := fun u => ∑ i, a u i • ContinuousLinearMap.proj i
  have hF (u : U) : HasFDerivAt (F u) (V u) z := by
    exact (HasFDerivAt.sum (u := univ) (A := fun (i : ι) (x : Vec ι) => a u i * x i)
      (A' := fun i => a u i • ContinuousLinearMap.proj i)
      (fun i _ => (hasFDerivAt_apply i z).const_mul _)).const_add c
  have hs := (HasFDerivAt.sum (u := univ) (A := fun u => f ∘ F u)
    (A' := fun u => d (F u z) • V u)
    (fun u _ => (hf _).comp_hasFDerivAt z (hF u))).const_mul
      (Fintype.card U : ℝ)⁻¹
  refine ⟨(Fintype.card U : ℝ)⁻¹ • ∑ u, d (F u z) • V u,?_,?_⟩
  · unfold average
    simp_rw [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
    exact hs
  · intro v
    simp only [gradient,Fintype.expect_eq_sum_div_card,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply,smul_eq_mul,F,V,ContinuousLinearMap.proj_apply,
      div_eq_inv_mul]
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

theorem gradient_bound (hB : 0 < B) (hd : ∀ x, |d x| ≤ L)
    (ha : ∀ v : Vec ι, (𝔼 u, (∑ i, a u i * v i)^2) ≤ B * ∑ i, v i^2)
    (z : Vec ι) : ∑ i, gradient a c d z i ^ 2 ≤ B * L^2 := by
  let v := gradient a c d z
  let s := fun u => ∑ i, a u i * v i
  let b := fun u => d (c + ∑ i, a u i * z i)
  have he : (𝔼 u, b u * s u) = ∑ i, v i^2 := by
    unfold s
    simp_rw [Finset.mul_sum, ← mul_assoc, expect_sum_comm, ← Finset.expect_mul]
    exact sum_congr rfl (fun i _ => (sq (v i)).symm)
  have h (u : U) : 2 * B * (b u * s u) ≤ B^2 * L^2 + s u^2 := by
    have h' : b u ^ 2 ≤ L^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd _) _
    linarith only [sq_nonneg (B*b u-s u),mul_le_mul_of_nonneg_left h' (sq_nonneg B)]
  have hh := expect_le_expect (s := univ) (fun u _ => h u)
  rw [← Finset.mul_expect, he, expect_add_distrib,Fintype.expect_const] at hh
  have hv : (𝔼 u, s u ^ 2) ≤ B * ∑ i, v i^2 := ha v
  change ∑ i, v i ^ 2 ≤ B * L^2
  exact le_of_mul_le_mul_left (by linarith only [hh,hv]) hB

theorem smooth_concentration (hB : 0 < B) (hL : 0 < L)
    (ha : ∀ v : Vec ι, (𝔼 u, (∑ i, a u i * v i)^2) ≤ B * ∑ i, v i^2)
    (hf : Continuous f) (hd : Continuous d) (hder : ∀ x, HasDerivAt f (d x) x)
    (hbound : ∀ x, |d x| ≤ L) {η : ℝ} (hη : 0 ≤ η) :
    (standard ι).real {z | η ≤ |average a c f z - ∫ x, average a c f x ∂standard ι|} ≤
      2 * Real.exp (-(2*η^2)/(π^2 * (B * L^2))) := by
  have hc : Continuous (average a c f) := by
    unfold average
    simp_rw [Fintype.expect_eq_sum_div_card]
    fun_prop
  have hg : Continuous (gradient a c d) := by
    unfold gradient
    simp_rw [Fintype.expect_eq_sum_div_card]
    fun_prop
  exact concentration hc hg (gradient_deriv a c hder)
    (gradient_bound a c hB hbound ha) (by positivity) hη

private theorem average_close {h : ℝ → ℝ} {δ : ℝ}
    (hh : ∀ t, |h t-f t| ≤ δ) (z : Vec ι) :
    |average a c h z - average a c f z| ≤ δ := by
  rw [average, average, ← expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty fun _ _ => hh _)

theorem average_concentration (hB : 0 < B) (hL : 0 < L)
    (ha : ∀ v : Vec ι, (𝔼 u, (∑ i, a u i * v i)^2) ≤ B * ∑ i, v i^2)
    (hf : ∀ x y, |f x - f y| ≤ L * |x-y|)
    {η : ℝ} (hη : 0 < η) :
    (standard ι).real {z | η ≤ |average a c f z - ∫ x, average a c f x ∂standard ι|} ≤
      2 * Real.exp (-(2*(η/2)^2)/(π^2 * (B * L^2))) := by
  obtain ⟨h,d,hc,hd,hder,hbound,hclose⟩ := approximate hL
    (show 0 < η/4 by positivity) hf
  have hb := smooth_concentration a c hB hL ha hc hd hder hbound (half_pos hη).le
  have hcont : Continuous (average a c h) := by
    unfold average
    simp_rw [Fintype.expect_eq_sum_div_card]
    fun_prop
  have hg : Continuous (gradient a c d) := by
    unfold gradient
    simp_rw [Fintype.expect_eq_sum_div_card]
    fun_prop
  have hh := test_integrable (fun t => rotate_preserves (t*(π/2))) hcont hg
    (gradient_deriv a c hder) (gradient_bound a c hB hbound ha)
  have hc' : LipschitzWith ⟨L,hL.le⟩ f := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using hf
  have hcont' : Continuous (average a c f) := by
    have hcf := hc'.continuous
    unfold average
    simp_rw [Fintype.expect_eq_sum_div_card]
    fun_prop
  have hi : Integrable (average a c f) (standard ι) := by
    refine (hh.norm.add (integrable_const (η/4))).mono' hcont'.aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    simp only [Pi.add_apply,Real.norm_eq_abs]
    have hc'' := average_close a c hclose z
    rw [abs_sub_comm] at hc''
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans hc'']
  have hdiff : |(∫ x, average a c h x ∂standard ι) - (∫ x, average a c f x ∂standard ι)| ≤ η/4 := by
    rw [← integral_sub hh hi,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := η/4) (ae_of_all _ ?_)).trans_eq ?_
    · intro x; rw [Real.norm_eq_abs]; exact average_close a c hclose x
    · simp
  refine (measureReal_mono ?_).trans hb
  intro z hz
  change η ≤ |average a c f z - ∫ x, average a c f x ∂standard ι| at hz
  change η/2 ≤ |average a c h z - ∫ x, average a c h x ∂standard ι|
  rw [le_abs] at hz ⊢
  rcases hz with hz | hz
  · left
    linarith only [hz,abs_le.mp (average_close a c hclose z),abs_le.mp hdiff]
  · right
    linarith only [hz,abs_le.mp (average_close a c hclose z),abs_le.mp hdiff]

end GP.Pisier
