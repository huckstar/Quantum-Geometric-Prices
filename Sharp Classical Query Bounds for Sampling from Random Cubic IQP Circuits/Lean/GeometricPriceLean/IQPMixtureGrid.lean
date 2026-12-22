import GeometricPriceLean.IQPMixtureSmooth

/-!
# Positive finite approximations to the smoothed square

The derivative bound in the center variable is uniform on the real line.
A single finite grid therefore controls all labels, including the tails.
-/

noncomputable section
namespace GP.Mixture
open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem kernel_deriv {v : ℝ≥0} (hv : 0 < v) (z : ℝ) :
    HasDerivAt (kernel 0 v) (-(z * kernel 0 v z) / (v:ℝ)) z := by
  have hp : (0:ℝ) < v := NNReal.coe_pos.mpr hv
  unfold kernel
  simp only [sub_zero]
  convert ((((hasDerivAt_id' z).pow 2).neg.div_const (2 * (v:ℝ))).exp) using 1
  norm_num
  ring

private theorem kernel_grad {v : ℝ≥0} (hv : 0 < v) (z : ℝ) :
    ‖-(z * kernel 0 v z) / (v:ℝ)‖ ≤ (2*(v:ℝ)+1)/(v:ℝ) := by
  have hp : (0:ℝ) < v := NNReal.coe_pos.mpr hv
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos hp,
    abs_of_pos (kernel_pos 0 v z)]
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [kernel, sub_zero, neg_div, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ z^2 + 1 := by nlinarith [sq_nonneg (|z|-1),sq_abs z]
    _ = (2*(v:ℝ))*(z^2/(2*(v:ℝ))) + 1 := by field_simp
    _ ≤ (2*(v:ℝ)+1)*Real.exp (z^2/(2*(v:ℝ))) := by
      have h := Real.add_one_le_exp (z^2/(2*(v:ℝ)))
      have hz : (0:ℝ) ≤ z^2/(2*(v:ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h hp.le]

theorem kernel_lipschitz {v : ℝ≥0} (hv : 0 < v) (s t x : ℝ) :
    |kernel s v x - kernel t v x| ≤ (2*(v:ℝ)+1)/(v:ℝ) * |s-t| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (kernel_deriv hv z).hasDerivWithinAt)
    (fun z _ => kernel_grad hv z) (Set.mem_univ (x-t)) (Set.mem_univ (x-s))
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show x-s-(x-t) = -(s-t) by ring, abs_neg] at h
  simpa only [kernel, sub_zero] using h

private def mass (v : ℝ≥0) (t : ℝ) := t^2 * scale v

private theorem mass_int (v : ℝ≥0) (a b : ℝ) :
    IntervalIntegrable (mass v) volume a b := by
  exact (show Continuous (mass v) by unfold mass; fun_prop).intervalIntegrable _ _

private theorem product_int (v : ℝ≥0) (a b x : ℝ) :
    IntervalIntegrable (fun t => mass v t * kernel t v x) volume a b := by
  exact (show Continuous (fun t => mass v t * kernel t v x) by
    unfold mass kernel; fun_prop).intervalIntegrable _ _

private theorem step_error {v : ℝ≥0} (hv : 0 < v) {a b : ℝ} (hab : a ≤ b)
    (x : ℝ) :
    |(∫ t in a..b, mass v t) * kernel a v x -
      (∫ t in a..b, mass v t * kernel t v x)| ≤
      (∫ t in a..b, mass v t) * ((2*(v:ℝ)+1)/(v:ℝ)*(b-a)) := by
  have h1 := (mass_int v a b).mul_const (kernel a v x)
  have h2 := product_int v a b x
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub h1 h2,
    ← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  apply intervalIntegral.integral_mono_on hab (h1.sub h2).abs ((mass_int v a b).mul_const _)
  intro t ht
  rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ mass v t from
    mul_nonneg (sq_nonneg _) (scale_pos hv).le)]
  refine mul_le_mul_of_nonneg_left ((kernel_lipschitz hv a t x).trans ?_)
    (mul_nonneg (sq_nonneg _) (scale_pos hv).le)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_of_nonpos (sub_nonpos.mpr ht.1)]
  linarith [ht.2]

private theorem mass_nonneg {v : ℝ≥0} (hv : 0 < v) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, mass v t :=
  intervalIntegral.integral_nonneg hab fun t _ =>
    mul_nonneg (sq_nonneg t) (scale_pos hv).le

theorem positive_grid {v : ℝ≥0} (hv : 0 < v) {A ε : ℝ} (ha : 0 < A) (he : 0 < ε) :
    ∃ (n : ℕ) (w c : Fin n → ℝ), (∀ i, 0 ≤ w i) ∧ ∀ x : ℝ,
      |(∑ i, w i * kernel (c i) v x) - smoothed A v x| ≤ ε := by
  let M := ∫ t in -A..A, mass v t
  let L := (2*(v:ℝ)+1)/(v:ℝ)
  have hM : 0 ≤ M := mass_nonneg hv (by linarith)
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (M*L*(2*A)/ε)
  have hn' : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let d := 2*A/(n:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hsmall : M * (L*d) ≤ ε := by
    rw [show M * (L*d) = M*L*(2*A)/(n:ℝ) by unfold d; ring, div_le_iff₀ hn']
    linarith only [(div_lt_iff₀ he).mp hn]
  let a := fun i : ℕ => -A + i*d
  have h0 : a 0 = -A := by simp [a]
  have hlast : a n = A := by
    unfold a d
    rw [mul_div_cancel₀ _ hn'.ne']
    ring
  have hstep (i : ℕ) : a (i+1) - a i = d := by
    unfold a; push_cast; ring
  have hmono (i : ℕ) : a i ≤ a (i+1) := sub_nonneg.mp ((hstep i).symm ▸ hd.le)
  let w := fun i => ∫ t in a i..a (i+1), mass v t
  have hw : ∑ i ∈ Finset.range n, w i = M := by
    unfold w M
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => mass_int v _ _),
      h0, hlast]
  refine ⟨n,fun i => w i,fun i => a i,fun i => mass_nonneg hv (hmono _),?_⟩
  intro x
  let f := fun i => ∫ t in a i..a (i+1), mass v t * kernel t v x
  have hf : ∑ i ∈ Finset.range n, f i = smoothed A v x := by
    unfold f
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => product_int v _ _ x),
      h0,hlast]
    rfl
  rw [Fin.sum_univ_eq_sum_range (fun i => w i * kernel (a i) v x), ← hf,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hsmall)
  rw [← hw, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simpa only [hstep] using step_error hv (hmono i) x

end GP.Mixture
