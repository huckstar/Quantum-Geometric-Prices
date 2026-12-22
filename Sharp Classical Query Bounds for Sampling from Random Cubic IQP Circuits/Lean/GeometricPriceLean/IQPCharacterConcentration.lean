import GeometricPriceLean.IQPCharacterAverage
import GeometricPriceLean.IQPRidge

/-!
# Concentration of the Gaussian character average and stability under smoothing

The nonzero coordinates are indexed by ι. We index the full Gaussian
vector by Option ι, with none denoting the constant component.
-/

noncomputable section
namespace GP.Pisier
open GP.Paths GP.Adaptive MeasureTheory ProbabilityTheory Module Finset
open scoped BigOperators

variable {ι U : Type} [Fintype ι] [Fintype U] [AddCommGroup U] [Module Bit U]
variable {ξ : ι → Dual Bit U} {p : ι → ℝ} {q B L η : ℝ} {f : ℝ → ℝ}

private theorem test_continuous (hL : 0 < L)
    (hf : ∀ x y, |f x - f y| ≤ L * |x-y|) : Continuous f := by
  have hc : LipschitzWith ⟨L,hL.le⟩ f := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using hf
  exact hc.continuous

/-- Conditional Gaussian tail, uniformly in the realized zero-fiber contribution c. -/
theorem character_concentration (hi : Function.Injective ξ) (hp : ∀ i, 0 ≤ p i)
    (hB : 0 < B) (hb : ∀ i, p i ≤ B) (hL : 0 < L)
    (hf : ∀ x y, |f x - f y| ≤ L * |x-y|) (hbound : ∀ x, |f x| ≤ 1)
    (hη : 0 < η) (c : ℝ) :
    (standard ι).real {z | η ≤ |average (coeffs ξ p) c f z - K (∑ i, p i) f c|} ≤
      2 * Real.exp (-(2*(η/2)^2)/(Real.pi^2 * (B * L^2))) := by
  rw [← conditional_mean ξ hp c (test_continuous hL hf) hbound]
  exact average_concentration _ _ hB hL (character_bound hi hp hb) hf hη


theorem K_lipschitz (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * |x-y|)
    (hbound : ∀ x, |f x| ≤ 1) (v x y : ℝ) :
    |K v f x - K v f y| ≤ L * |x-y| := by
  have hc := test_continuous hL hf
  have hi (a : ℝ) : Integrable (fun z => f (a + Real.sqrt v * z)) (gaussianReal 0 1) := by
    have h : Continuous (fun z => f (a + Real.sqrt v * z)) := by fun_prop
    exact (integrable_const (1 : ℝ)).mono' h.aestronglyMeasurable
      (ae_of_all _ (fun _ => by rw [Real.norm_eq_abs]; exact hbound _))
  unfold K
  rw [← integral_sub (hi x) (hi y), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := L * |x-y|) (ae_of_all _ ?_)).trans_eq ?_
  · intro z
    rw [Real.norm_eq_abs]
    simpa only [add_sub_add_right_eq_sub] using hf (x + Real.sqrt v * z) (y + Real.sqrt v * z)
  · simp

private theorem projection_distance (a : Vec ι) (ha : ∑ i, a i^2 ≤ 1) (x y : Vec ι) :
    |(∑ i, a i * x i) - (∑ i, a i * y i)| ≤ Real.sqrt (∑ i, (x i - y i)^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (sum_mul_sq_le_sq_mul_sq univ a (fun i => x i - y i)).trans
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) ha)

/-- The discrepancy for the full vector, with mass q on the zero fiber. -/
def discrepancy (ξ : ι → Dual Bit U) (p : ι → ℝ) (q : ℝ) (f : ℝ → ℝ)
    (z : Vec (Option ι)) :=
  average (coeffs ξ p) (Real.sqrt q * z none) f (fun i => z (some i)) -
    K (∑ i, p i) f (Real.sqrt q * z none)

/-- Both terms in the discrepancy have Lipschitz constant at most L in the
full vector. This includes perturbations of the zero coordinate. -/
theorem discrepancy_lipschitz (ξ : ι → Dual Bit U)
    (hq : 0 ≤ q) (hp : ∀ i, 0 ≤ p i) (hm : q + ∑ i, p i ≤ 1)
    (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * |x-y|)
    (hbound : ∀ x, |f x| ≤ 1) (x y : Vec (Option ι)) :
    |discrepancy ξ p q f x - discrepancy ξ p q f y| ≤
      2 * L * Real.sqrt (∑ i, (x i - y i)^2) := by
  let D := Real.sqrt (∑ i, (x i - y i)^2)
  let A (z : Vec (Option ι)) :=
    average (coeffs ξ p) (Real.sqrt q * z none) f (fun i => z (some i))
  let H (z : Vec (Option ι)) := K (∑ i, p i) f (Real.sqrt q * z none)
  have hA : |A x - A y| ≤ L * D := by
    unfold A average
    rw [← expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
    intro u _
    refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    let a : Vec (Option ι) := fun j => j.elim (Real.sqrt q) (coeffs ξ p u)
    have ha : ∑ i, a i^2 ≤ 1 := by
      rw [Fintype.sum_option]
      simp only [a, Option.elim_none, Option.elim_some, Real.sq_sqrt hq, coeffs_sq_sum ξ hp u]
      exact hm
    have h := projection_distance a ha x y
    rw [Fintype.sum_option, Fintype.sum_option (fun i => a i * y i)] at h
    exact h
  have hH : |H x - H y| ≤ L * D := by
    refine (K_lipschitz hL hf hbound _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt hq, Fintype.sum_option]
    have hq' : q ≤ 1 := (le_add_of_nonneg_right (sum_nonneg (fun i _ => hp i))).trans hm
    exact (mul_le_of_le_one_left (sq_nonneg _) hq').trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  change |(A x - H x) - (A y - H y)| ≤ _
  rw [sub_sub_sub_comm, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  change _ ≤ 2 * L * D
  linarith only [hA,hH]


/-- Fubini over the constant coordinate removes conditioning without a dimension factor. -/
theorem discrepancy_tail (hi : Function.Injective ξ) (hp : ∀ i, 0 ≤ p i)
    (hB : 0 < B) (hb : ∀ i, p i ≤ B) (hL : 0 < L)
    (hf : ∀ x y, |f x - f y| ≤ L * |x-y|) (hbound : ∀ x, |f x| ≤ 1)
    (hη : 0 < η) (q : ℝ) :
    (standard (Option ι)).real {z | η ≤ |discrepancy ξ p q f z|} ≤
      2 * Real.exp (-(2*(η/2)^2)/(Real.pi^2 * (B * L^2))) := by
  let S := {z | η ≤ |discrepancy ξ p q f z|}
  let R := 2 * Real.exp (-(2*(η/2)^2)/(Real.pi^2 * (B * L^2)))
  have hr : 0 ≤ R := by unfold R; positivity
  have hc : Continuous (discrepancy ξ p q f) := by
    have hcf := test_continuous hL hf
    have hk := test_continuous hL (K_lipschitz hL hf hbound (∑ i, p i))
    unfold discrepancy average
    simp_rw [Fintype.expect_eq_sum_div_card]
    fun_prop
  have hs : MeasurableSet S := measurableSet_le measurable_const hc.abs.measurable
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm
  have hm : ((standard ι).prod (gaussianReal 0 1)).map e = standard (Option ι) :=
    Measure.pi_map_piOptionEquivProd (fun _ : Option ι => gaussianReal 0 1)
  change ((standard (Option ι)) S).toReal ≤ R
  refine ENNReal.toReal_le_of_le_ofReal hr ?_
  rw [← hm, e.map_apply, Measure.prod_apply_symm (hs.preimage e.measurable)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal R) ?_).trans_eq (by simp)
  intro y
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hr).mpr ?_
  exact character_concentration hi hp hB hb hL hf hbound hη (Real.sqrt q * y)


private theorem projection_sup (a : Vec ι) (ha : ∀ i, |a i| ≤ 1) (x y : Vec ι) :
    |(∑ i, a i * x i) - (∑ i, a i * y i)| ≤ Fintype.card ι * ‖x - y‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, ‖x - y‖ := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans ?_
      exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (x - y) i)
    _ = _ := by simp

/-- A sup-norm version suitable for coordinatewise smoothing. Each weight is
at most one. This version does not use the normalization of the total mass. -/
theorem discrepancy_sup (ξ : ι → Dual Bit U)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * |x-y|)
    (hbound : ∀ x, |f x| ≤ 1) (x y : Vec (Option ι)) :
    |discrepancy ξ p q f x - discrepancy ξ p q f y| ≤
      2 * L * Fintype.card (Option ι) * ‖x-y‖ := by
  let D := (Fintype.card (Option ι) : ℝ) * ‖x-y‖
  let A (z : Vec (Option ι)) :=
    average (coeffs ξ p) (Real.sqrt q * z none) f (fun i => z (some i))
  let H (z : Vec (Option ι)) := K (∑ i, p i) f (Real.sqrt q * z none)
  have hq1 : |Real.sqrt q| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs, Real.sq_sqrt hq]
    exact Real.sqrt_le_one.mpr hq'
  have hA : |A x - A y| ≤ L * D := by
    unfold A average
    rw [← expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
    intro u _
    refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    let a : Vec (Option ι) := fun j => j.elim (Real.sqrt q) (coeffs ξ p u)
    have ha (j : Option ι) : |a j| ≤ 1 := by
      cases j with
      | none => exact hq1
      | some i =>
        have he : (a (some i))^2 = p i := by
          simp only [a, Option.elim_some, coeffs, mul_pow, sign_sq, mul_one, Real.sq_sqrt (hp i)]
        exact (Real.le_sqrt_of_sq_le ((sq_abs _).trans he).le).trans (Real.sqrt_le_one.mpr (hp' i))
    have h := projection_sup a ha x y
    rw [Fintype.sum_option, Fintype.sum_option (fun i => a i * y i)] at h
    exact h
  have hH : |H x - H y| ≤ L * D := by
    refine (K_lipschitz hL hf hbound _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hq1).trans ?_
    refine (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (x - y) none).trans ?_)
    exact le_mul_of_one_le_left (norm_nonneg _)
      (by exact_mod_cast Fintype.card_pos (α := Option ι))
  change |(A x - H x) - (A y - H y)| ≤ _
  rw [sub_sub_sub_comm, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  unfold D at hA hH
  linarith only [hA,hH]

end GP.Pisier
