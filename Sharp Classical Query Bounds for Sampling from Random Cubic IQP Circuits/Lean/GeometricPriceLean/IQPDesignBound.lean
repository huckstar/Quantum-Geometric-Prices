import GeometricPriceLean.IQPDesignSplit
import GeometricPriceLean.IQPCharacterConcentration

/-! A deterministic set of light fibers contributes the variance in
the Gaussian test. The heavy fibers supply arbitrary row offsets. -/
noncomputable section
namespace GP.Design
open GP.Pisier GP.Paths GP.Adaptive MeasureTheory ProbabilityTheory Finset Module
open scoped BigOperators

variable {ι U : Type} [Fintype ι] [Fintype U] [AddCommGroup U] [Module Bit U]
variable {p : ι → ℝ} {B L R η : ℝ} {f : ℝ → ℝ}

theorem shifted_mean (ξ : ι → Dual Bit U) (hp : ∀ i, 0 ≤ p i)
    (c : U → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1)
    (hR : ∀ x : ℝ, K (∑ i, p i) f x ≤ R) :
    (∫ z, translated (coeffs ξ p) c f z ∂standard ι) ≤ R := by
  let F (u : U) (z : Vec ι) := f (c u + ∑ i, coeffs ξ p u i * z i)
  have hF (u : U) : Integrable (F u) (standard ι) := by
    have hc : Continuous (F u) := by unfold F; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
    exact ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact hb _)
  have hm (u : U) : (∫ z, F u z ∂standard ι) ≤ R := by
    have h := hR (c u)
    rw [← coeffs_sq_sum ξ hp u] at h
    exact (mean_projection _ _ hf).trans_le h
  change (∫ z, 𝔼 u, F u z ∂standard ι) ≤ R
  simp_rw [Fintype.expect_eq_sum_div_card, integral_div,
    integral_finset_sum univ (fun u _ => hF u), ← Fintype.expect_eq_sum_div_card]
  exact expect_le univ_nonempty (fun u _ => hm u)

def light (p : ι → ℝ) (B : ℝ) (i : ι) := if p i ≤ B then p i else 0

def score (ξ : ι → Dual Bit U) (p : ι → ℝ) (f : ℝ → ℝ) (z : Vec ι) :=
  𝔼 u, f (∑ i, coeffs ξ p u i * z i)

theorem score_stitch (ξ : ι → Dual Bit U) (p : ι → ℝ) (B : ℝ) (f : ℝ → ℝ) (x y : Vec ι) :
    score ξ p f (stitch (fun i => p i ≤ B) (x,y)) =
      translated (coeffs ξ (light p B))
        (fun u => ∑ i, if p i ≤ B then 0 else coeffs ξ p u i * y i) f x := by
  unfold score translated
  apply expect_congr rfl
  intro u _
  congr 1
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i ≤ B <;> simp [stitch,light,hi,coeffs]

theorem score_continuous (ξ : ι → Dual Bit U) (p : ι → ℝ) (hc : Continuous f) :
    Continuous (score ξ p f) := by
  unfold score
  simp_rw [Fintype.expect_eq_sum_div_card]
  fun_prop

theorem score_tail {ξ : ι → Dual Bit U} (hi : Function.Injective ξ)
    (hp : ∀ i, 0 ≤ p i) (hB : 0 < B) (hL : 0 < L)
    (hf : ∀ x y, |f x-f y| ≤ L*|x-y|) (hg : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hR : ∀ x : ℝ, K (∑ i, light p B i) f x ≤ R) (hη : 0 < η) :
    (standard ι).real {z | R + η ≤ |score ξ p f z|} ≤
      2 * Real.exp (-(2*(η/2)^2)/(Real.pi^2 * (B * L^2))) := by
  have hLip : LipschitzWith ⟨L,hL.le⟩ f := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using hf
  have hm := (score_continuous ξ p hLip.continuous).abs.measurable
  refine stitch_probability (fun i => p i ≤ B) _ (measurableSet_le measurable_const hm)
    (by positivity) ?_
  intro y
  let c (u : U) := ∑ i, if p i ≤ B then 0 else coeffs ξ p u i * y i
  have hlo (i) : 0 ≤ light p B i := by unfold light; split; exact hp i; exact le_rfl
  have hhi (i) : light p B i ≤ B := by unfold light; split; assumption; exact hB.le
  have hf1 (x) : |f x| ≤ 1 := by rw [abs_of_nonneg (hg x).1]; exact (hg x).2
  have he := shifted_mean ξ hlo c hLip.continuous hf1 hR
  refine (measureReal_mono ?_).trans (translated_tail (coeffs ξ (light p B)) c hB hL
    (character_bound hi hlo hhi) hf hη)
  intro x hx
  change R + η ≤ |score ξ p f (stitch (fun i => p i ≤ B) (x,y))| at hx
  have h0 (z : Vec ι) : 0 ≤ score ξ p f z := expect_nonneg (fun _ _ => (hg _).1)
  rw [abs_of_nonneg (h0 _), score_stitch] at hx
  change R + η ≤ translated (coeffs ξ (light p B)) c f x at hx
  simp only [Set.mem_setOf_eq]
  refine le_trans ?_ (le_abs_self _)
  linarith only [hx,he]

theorem score_sup (ξ : ι → Dual Bit U) (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (hL : 0 < L) (hf : ∀ x y, |f x - f y| ≤ L * |x-y|) (x y : Vec ι) :
    |score ξ p f x - score ξ p f y| ≤ 2 * L * Fintype.card ι * ‖x-y‖ := by
  rw [score,score,← expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
  intro u _
  refine (hf _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  have h : |∑ i, (coeffs ξ p u i * x i - coeffs ξ p u i * y i)| ≤
      (Fintype.card ι:ℝ) * ‖x-y‖ := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : ι, ‖x - y‖ := by
        apply sum_le_sum
        intro i _
        have ha : |coeffs ξ p u i| ≤ 1 := by
          have he : (coeffs ξ p u i)^2 = p i := by
            simp only [coeffs, mul_pow, sign_sq, mul_one, Real.sq_sqrt (hp i)]
          exact (Real.le_sqrt_of_sq_le ((sq_abs _).trans he).le).trans (Real.sqrt_le_one.mpr (hp' i))
        rw [← mul_sub, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans ?_
        exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (x - y) i)
      _ = _ := by simp
  have h0 := mul_le_mul_of_nonneg_left h hL.le
  exact h0.trans (by rw [← mul_assoc]; gcongr; linarith)

end GP.Design
