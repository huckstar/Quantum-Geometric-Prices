import GeometricPriceLean.IQPCubic
import GeometricPriceLean.IQPRidgeBase

/-!
# Gaussian averages over binary linear characters

The character index can be any finite collection of distinct functionals.
No independence of the signs under a uniform shift is assumed.
-/

noncomputable section
namespace GP.Pisier
open GP.Paths GP.Adaptive MeasureTheory ProbabilityTheory Module Finset
open scoped BigOperators

variable {ι U : Type} [Fintype ι] [Fintype U] [AddCommGroup U] [Module Bit U]


def coeffs (ξ : ι → Dual Bit U) (p : ι → ℝ) (u : U) (i : ι) : ℝ :=
  Real.sqrt (p i) * paritySign (ξ i u)

omit [Fintype U] in
theorem coeffs_sq_sum (ξ : ι → Dual Bit U) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (u : U) :
    ∑ i, coeffs ξ p u i ^ 2 = ∑ i, p i := by
  simp only [coeffs, mul_pow, sign_sq, mul_one, Real.sq_sqrt (hp _)]

/-- Distinct linear functionals give orthogonal signs even when some of them
are linear combinations of others. -/
theorem orthogonal_signs {φ ψ : Dual Bit U} (hn : φ ≠ ψ) :
    (𝔼 u, paritySign (φ u) * paritySign (ψ u)) = 0 := by
  have hne : φ + ψ ≠ 0 := by
    intro h
    apply hn
    apply add_right_cancel (b := ψ)
    rw [h]
    ext u
    change 0 = ψ u + ψ u
    rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]
  simp only [Fintype.expect_eq_sum_div_card, ← sign_add, ← LinearMap.add_apply,
    GP.Cubic.sign_sum _ hne, zero_div]

theorem character_energy {ξ : ι → Dual Bit U} (hi : Function.Injective ξ)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (z : Vec ι) :
    (𝔼 u, (∑ i, coeffs ξ p u i * z i)^2) = ∑ i, p i * z i^2 := by
  classical
  simp only [sq, sum_mul_sum]
  rw [Finset.expect_sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [Finset.expect_sum_comm, sum_eq_single i]
  · simp only [← sq, mul_pow, coeffs, sign_sq, mul_one, Real.sq_sqrt (hp i),
      Fintype.expect_const]
  · intro j _ hji
    have h (u : U) :
        coeffs ξ p u i * z i * (coeffs ξ p u j * z j) =
          (Real.sqrt (p i) * z i * (Real.sqrt (p j) * z j)) *
            (paritySign (ξ i u) * paritySign (ξ j u)) := by
      unfold coeffs
      ring
    simp only [h, ← Finset.mul_expect, orthogonal_signs (hi.ne hji.symm), mul_zero]
  · simp

theorem character_bound {ξ : ι → Dual Bit U} (hi : Function.Injective ξ)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {B : ℝ} (hb : ∀ i, p i ≤ B) (z : Vec ι) :
    (𝔼 u, (∑ i, coeffs ξ p u i * z i)^2) ≤ B * ∑ i, z i^2 := by
  rw [character_energy hi hp, Finset.mul_sum]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _))


open Complex in
private theorem weighted_transform (a : Vec ι) :
    (∫ z, Complex.exp (((∑ i, a i * z i : ℝ) : ℂ) * I) ∂standard ι) =
      Complex.exp (-((∑ i, a i ^ 2 : ℝ) : ℂ) / 2) := by
  have hd (c : ℝ) :
      (∫ t : ℝ, Complex.exp ((c : ℂ) * (t : ℂ) * I) ∂gaussianReal 0 1) =
        Complex.exp (-((c : ℂ) ^ 2) / 2) := by
    rw [← charFun_apply_real, charFun_gaussianReal]
    simp [neg_div]
  unfold standard
  simp_rw [ofReal_sum, ofReal_mul, Finset.sum_mul, Complex.exp_sum]
  rw [GP.Smoothing.pi_integral _ (fun i t => Complex.exp ((a i : ℂ) * (t : ℂ) * I))]
  simp_rw [hd, ← Complex.exp_sum, ofReal_pow, ← Finset.sum_div, Finset.sum_neg_distrib]

open Complex in
/-- All linear projections, including the zero projection, have the indicated
scaled standard normal law. -/
theorem projection_eq (a : Vec ι) :
    (standard ι).map (fun z => ∑ i, a i * z i) =
      (gaussianReal 0 1).map (fun x => Real.sqrt (∑ i, a i^2) * x) := by
  have hc : Continuous (fun z : Vec ι => ∑ i, a i * z i) := by fun_prop
  apply Measure.ext_of_charFun
  funext t
  have hw : Continuous (fun z : ℝ => Complex.exp ((t : ℂ) * (z : ℂ) * I)) := by fun_prop
  rw [charFun_map_mul, charFun_gaussianReal, charFun_apply_real,
    integral_map hc.aemeasurable hw.aestronglyMeasurable]
  have hlin (z : Vec ι) : (t : ℂ) * ((∑ i, a i * z i : ℝ) : ℂ) =
      ((∑ i, (t * a i) * z i : ℝ) : ℂ) := by
    rw [← ofReal_mul, Finset.mul_sum]
    simp_rw [mul_assoc]
  simp_rw [hlin]
  rw [weighted_transform (fun i => t * a i)]
  simp_rw [mul_pow, ← Finset.mul_sum]
  have hs : ((Real.sqrt (∑ i, a i ^ 2) : ℝ) : ℂ) ^ 2 = ((∑ i, a i ^ 2 : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [ofReal_mul, ofReal_pow, mul_pow, hs, ofReal_zero, NNReal.coe_one, ofReal_one]
  congr 1
  ring


/-- The scalar Gaussian smoothing operator K_v applied at c. -/
def K (v : ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  ∫ x, f (c + Real.sqrt v * x) ∂gaussianReal 0 1

theorem mean_projection (a : Vec ι) (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z, f (c + ∑ i, a i * z i) ∂standard ι) = K (∑ i, a i ^ 2) f c := by
  have h : Continuous (fun x => f (c + x)) := by fun_prop
  have ha : Continuous (fun z : Vec ι => ∑ i, a i * z i) := by fun_prop
  have hs : Continuous (fun x => Real.sqrt (∑ i, a i^2) * x) := by fun_prop
  have hmap := congrArg (fun μ : Measure ℝ => ∫ x, f (c + x) ∂μ) (projection_eq a)
  change (∫ x, f (c + x) ∂(standard ι).map (fun z => ∑ i, a i * z i)) =
    (∫ x, f (c + x) ∂(gaussianReal 0 1).map (fun x => Real.sqrt (∑ i, a i^2) * x)) at hmap
  rw [integral_map ha.aemeasurable h.aestronglyMeasurable,
      integral_map hs.aemeasurable h.aestronglyMeasurable] at hmap
  exact hmap

/-- Fix the contribution c from the zero fiber. Averaging over the other
independent Gaussian coordinates has the stated mean for every c. -/
theorem conditional_mean (ξ : ι → Dual Bit U) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ z, average (coeffs ξ p) c f z ∂standard ι) = K (∑ i, p i) f c := by
  let F (u : U) (z : Vec ι) := f (c + ∑ i, coeffs ξ p u i * z i)
  have hF (u : U) : Integrable (F u) (standard ι) := by
    have hc : Continuous (F u) := by unfold F; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact hb _)
  have hm (u : U) : (∫ z, F u z ∂standard ι) = K (∑ i, p i) f c := by
    rw [← coeffs_sq_sum ξ hp u]
    exact mean_projection _ _ hf
  change (∫ z, 𝔼 u, F u z ∂standard ι) = _
  simp_rw [Fintype.expect_eq_sum_div_card, integral_div, integral_finset_sum univ
    (fun u _ => hF u), hm]
  rw [← Fintype.expect_eq_sum_div_card, Fintype.expect_const]

end GP.Pisier
