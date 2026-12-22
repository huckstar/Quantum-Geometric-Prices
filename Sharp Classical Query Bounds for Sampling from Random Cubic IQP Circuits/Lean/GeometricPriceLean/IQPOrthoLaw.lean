import GeometricPriceLean.IQPReference
import GeometricPriceLean.IQPPhaseLaw
import GeometricPriceLean.IQPRotationBase

/-!
# Orthogonal coefficient rows and the uniform tape

An orthonormal family of real coefficient rows sends the common site
Gaussian to independent standard normals. The corresponding cubic-phase
law is the exact pushforward of a single uniform coefficient tape.
-/

noncomputable section
open GP.Cubic GP.Moments MeasureTheory
open scoped BigOperators

variable {m : ℕ} {ι : Type} [Fintype ι]

namespace GP.Reference
open GP.Box GP.Characteristic GP.Smoothing GP.Pisier
open ProbabilityTheory Complex BoundedContinuousFunction

/-- Equality of the ordinary Fourier transforms determines a finite measure
on the coordinate space. The dot product separates vectors even though
the default norm on functions is the supremum norm. -/
theorem law_ext {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w, transform μ w = transform ν w) : μ = ν := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun x y => ∑ i, y i * x i)
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm, Finset.mul_sum])
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [mul_assoc, Finset.mul_sum])
  have sep (x : ι → ℝ) (hx : x ≠ 0) : L x ≠ 0 := by
    intro hz
    apply hx
    funext i
    have he : ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j * x j = 0 := by
      change L x (Pi.single i 1) = 0
      rw [hz]
      rfl
    simpa [Pi.single_apply, ite_mul] using he
  have hc : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => L p.1 p.2) := by
    change Continuous (fun p : (ι → ℝ) × (ι → ℝ) => ∑ i, p.2 i * p.1 i)
    fun_prop
  refine ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one
    (V := ι → ℝ) (W := ι → ℝ) (P := μ) (P' := ν) (L := L) sep hc ?_
  intro w
  simp_rw [char_apply, Real.probChar_apply]
  exact h w

theorem standard_transform (w : ι → ℝ) :
    transform (standard ι) w = normalCF (∑ i, w i ^ 2) := by
  have hd (a : ℝ) :
      (∫ t : ℝ, Complex.exp ((a : ℂ) * (t : ℂ) * I) ∂gaussianReal 0 1) =
        Complex.exp (-((a : ℂ) ^ 2) / 2) := by
    rw [← charFun_apply_real, charFun_gaussianReal]
    simp [neg_div]
  unfold transform standard normalCF
  simp_rw [ofReal_sum, ofReal_mul, Finset.sum_mul, Complex.exp_sum]
  rw [pi_integral _ (fun i t => Complex.exp ((w i : ℂ) * (t : ℂ) * I))]
  simp_rw [hd, ← Complex.exp_sum, ofReal_pow, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem variance_of_orthonormal [DecidableEq ι] (b : ι → Site m → ℝ)
    (h : ∀ i j, ∑ x, b i x * b j x = if i = j then 1 else 0) (w : ι → ℝ) :
    ∑ x, combine b w x ^ 2 = ∑ i, w i ^ 2 := by
  simp only [combine, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have he (j : ι) (x : Site m) :
      w i * b i x * (w j * b j x) = (w i * w j) * (b i x * b j x) := by ring
  simp only [he, ← Finset.mul_sum, h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The joint reference vector has independent standard normal entries. -/
theorem law_of_orthonormal [DecidableEq ι] (b : ι → Site m → ℝ)
    (h : ∀ i j, ∑ x, b i x * b j x = if i = j then 1 else 0) :
    law b = standard ι := by
  apply law_ext
  intro w
  rw [transform_law, variance_of_orthonormal b h, standard_transform]

end GP.Reference

namespace GP.PhaseLaw

omit [Fintype ι] in
theorem integral (b : ι → Site m → ℝ) (f : (ι → ℝ) → ℝ) (hf : Measurable f) :
    (∫ z, f z ∂law b) = 𝔼 X, f (fun i => sumPhase (b i) X) := by
  rw [law, integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable,
    uniform, integral_smul_measure, integral_count, Fintype.expect_eq_sum_div_card]
  simp [div_eq_mul_inv, mul_comm]

omit [Fintype ι] in
theorem mass (b : ι → Site m → ℝ) (s : Set (ι → ℝ)) (hs : MeasurableSet s) :
    (law b).real s =
      𝔼 X, s.indicator (1 : (ι → ℝ) → ℝ) (fun i => sumPhase (b i) X) := by
  rw [← integral_indicator_one hs, integral b _ (measurable_one.indicator hs)]

end GP.PhaseLaw
