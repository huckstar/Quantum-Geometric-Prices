import GeometricPriceLean.IQPCharacterAverage

/-!
# Increasing the variance of a Gaussian smoothing

Splitting a centered normal into two independent centered normals shows
that any bound uniform in the shift remains valid at larger variance.
-/

namespace GP.Spread
open MeasureTheory ProbabilityTheory GP.Pisier Real

/-- Gaussian smoothing adds the two variances, including when one is zero. -/
theorem K_add {g : ℝ → ℝ} (hg : Continuous g) (hr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (c : ℝ) :
    K (s+t) g c = K s (K t g) c := by
  let F (z : ℝ × ℝ) := g (c + √s * z.1 + √t * z.2)
  have hi : Integrable F ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hc : Continuous F := by unfold F; fun_prop
    refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ ?_)
    intro z
    unfold F
    rw [Real.norm_of_nonneg (hr _).1]
    exact (hr _).2
  have hm := mean_projection (ι := Fin 2) ![√s, √t] c hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.sq_sqrt hs, Real.sq_sqrt ht, ← add_assoc] at hm
  have hmap := (measurePreserving_finTwoArrow (gaussianReal 0 1)).integral_comp' F
  rw [integral_prod F hi] at hmap
  exact hm.symm.trans hmap

/-- Uniform upper bounds are preserved by convolution with an independent
Gaussian of arbitrary nonnegative variance. -/
theorem extend_of_le {g : ℝ → ℝ} (hg : Continuous g) (hr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {R t : ℝ} (ht : 0 ≤ t) (hb : ∀ c, K t g c ≤ R)
    {v : ℝ} (hv : t ≤ v) (c : ℝ) : K v g c ≤ R := by
  rw [← sub_add_cancel v t, K_add hg hr (sub_nonneg.mpr hv) ht, K]
  refine (integral_mono_of_nonneg ?_ (integrable_const R)
    (ae_of_all _ (fun x => hb (c + √(v-t) * x)))).trans_eq (by simp)
  exact ae_of_all _ fun _ => integral_nonneg (fun _ => (hr _).1)

theorem extend {g : ℝ → ℝ} (hg : Continuous g) (hr : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {R : ℝ} (hb : ∀ c, K (1/4) g c ≤ R) {v : ℝ} (hv : 1/4 ≤ v) (c : ℝ) :
    K v g c ≤ R :=
  extend_of_le hg hr (by norm_num) hb hv c

end GP.Spread
