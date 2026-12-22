import GeometricPriceLean.IQPCovariance
import GeometricPriceLean.IQPBands

/-! The normalized sums of a correlated pair of sign vectors.
The same finite law gives the cosine transform and the two band
statistics in the discrete covariance inequality. -/
namespace GP.Covariance
open MeasureTheory GP.Smoothing GP.Bands Finset
open scoped ENNReal
noncomputable section
variable {n : ℕ}

private instance cubeFinite : (n : ℕ) → Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI := cubeFinite n
    exact inferInstanceAs (Fintype (Bool × Cube n))


private theorem sum_cube {E : Type} [AddCommMonoid E] (f : Cube (n+1) → E) :
    ∑ x, f x = (∑ x : Cube n, f (true,x)) + ∑ x : Cube n, f (false,x) := by
  change (∑ x : Bool × Cube n, f x) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]

private theorem sum_zero {E : Type} [AddCommMonoid E] (f : Cube 0 → E) :
    ∑ x, f x = f () := by
  change (∑ x : Unit, f x) = _
  simp

private def chance (ρ : ℝ) (a b : Bool) := if a = b then (1+ρ)/2 else (1-ρ)/2

private def condP (ρ : ℝ) : {n : ℕ} → Cube n → Cube n → ℝ
  | 0, _, _ => 1
  | _+1, (a,x), (b,y) => chance ρ a b * condP ρ x y

private def wt (ρ : ℝ) (x y : Cube n) := ((2:ℝ)⁻¹)^n * condP ρ x y

private theorem nonneg (ρ : ℝ) (hr : |ρ| ≤ 1) (x y : Cube n) : 0 ≤ wt ρ x y := by
  unfold wt
  apply mul_nonneg (by positivity)
  induction n with
  | zero => simp [condP]
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    rw [condP]
    apply mul_nonneg _ (ih _ _)
    unfold chance
    split <;> linarith [abs_le.mp hr]

private theorem avg_sum (f : Cube n → ℝ) :
    ∑ x, ((2:ℝ)⁻¹)^n * f x = avg f := by
  induction n with
  | zero => rw [sum_zero]; simp [avg]
  | succ n ih =>
    rw [sum_cube, avg]
    simp_rw [pow_succ', mul_assoc, ← Finset.mul_sum] at *
    rw [ih, ih]
    ring

private theorem noise_sum (ρ : ℝ) (x : Cube n) (g : Cube n → ℝ) :
    ∑ y, condP ρ x y * g y = noise ρ g x := by
  induction n with
  | zero => rw [sum_zero]; simp [condP, noise]
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    rw [sum_cube, noise]
    simp_rw [condP, mul_assoc, ← Finset.mul_sum, ih]
    cases a <;> simp [chance, add_comm]

private theorem avg_cross (ρ : ℝ) (f g : Cube n → ℝ) :
    (∑ xy : Cube n × Cube n, wt ρ xy.1 xy.2 * (f xy.1 * g xy.2)) =
      avg (fun x => f x * noise ρ g x) := by
  rw [Fintype.sum_prod_type, ← avg_sum]
  apply sum_congr rfl
  intro x _
  rw [← noise_sum, Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by unfold wt; ring

private def scaled (x y : Cube n) : Fin 2 → ℝ :=
  ![signSum x / Real.sqrt n, signSum y / Real.sqrt n]

def law (ρ : ℝ) (n : ℕ) : Measure (Fin 2 → ℝ) :=
  ∑ p : Cube n × Cube n, ENNReal.ofReal (wt ρ p.1 p.2) • Measure.dirac (scaled p.1 p.2)

theorem law_probability (ρ : ℝ) (hr : |ρ| ≤ 1) (n : ℕ) : IsProbabilityMeasure (law ρ n) := by
  constructor
  have h := avg_cross ρ (fun _ : Cube n => 1) (fun _ => 1)
  simp only [noise_const, one_mul, mul_one, avg_const] at h
  simp only [law, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => nonneg ρ hr p.1 p.2), h, ENNReal.ofReal_one]

private theorem integral_law {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ρ : ℝ) (hr : |ρ| ≤ 1) (n : ℕ) (f : (Fin 2 → ℝ) → E) :
    (∫ z, f z ∂law ρ n) =
      ∑ p : Cube n × Cube n, wt ρ p.1 p.2 • f (scaled p.1 p.2) := by
  rw [law, integral_finset_sum_measure (fun _ _ => integrable_dirac.smul_measure ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (nonneg ρ hr _ _)]


private theorem scale_iff (hn : 0 < n) (x : Cube n) :
    |signSum x / Real.sqrt n| ≤ 1 ↔ |signSum x| ≤ Real.sqrt n := by
  rw [abs_div, abs_of_pos (show 0 < Real.sqrt n by positivity), div_le_iff₀ (by positivity), one_mul]

theorem law_joint (ρ : ℝ) (hr : |ρ| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (law ρ n).real (strip Finset.univ 1) = pair ρ (band n) := by
  rw [← integral_indicator_one (strip_measurable _ _), integral_law ρ hr, pair, ← avg_cross]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  by_cases h : |signSum x| ≤ Real.sqrt n <;>
    simp [Set.indicator, strip, Fin.forall_fin_two, scaled, scale_iff hn, band, h]

theorem law_marginal (ρ : ℝ) (hr : |ρ| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (law ρ n).real (strip {0} 1) = avg (band n) := by
  have h := avg_cross ρ (band n) (fun _ => 1)
  simp only [noise_const, mul_one] at h
  rw [← integral_indicator_one (strip_measurable _ _), integral_law ρ hr, ← h]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  simp [Set.indicator, strip, scaled, scale_iff hn, band]


open Complex

private def wave (ρ a b : ℝ) (x y : Cube n) :=
  (wt ρ x y : ℂ) * Complex.exp (((a * signSum x + b * signSum y : ℝ) : ℂ) * I)

private def step (ρ a b : ℝ) (c d : Bool) :=
  ((chance ρ c d : ℂ) / 2) *
  Complex.exp (((a * (if c then 1 else -1) + b * (if d then 1 else -1) : ℝ) : ℂ) * I)

private theorem wave_step (ρ a b : ℝ) (c d : Bool) (x y : Cube n) :
    wave ρ a b (n := n+1) (c,x) (d,y) = step ρ a b c d * wave ρ a b x y := by
  rw [wave, wt, condP, signSum, signSum, pow_succ, step, wave, wt]
  rw [show a * ((if c then 1 else -1) + signSum x) + b * ((if d then 1 else -1) + signSum y) =
      (a * (if c then 1 else -1) + b * (if d then 1 else -1)) + (a * signSum x + b * signSum y) by ring,
      ofReal_add, add_mul, Complex.exp_add]
  push_cast
  ring

private theorem steps (ρ a b : ℝ) :
    ∑ c : Bool, ∑ d : Bool, step ρ a b c d =
      (((1+ρ)/2 * Real.cos (a+b) + (1-ρ)/2 * Real.cos (a-b) : ℝ) : ℂ) := by
  simp only [Fintype.sum_bool, step, chance, if_true, Bool.true_eq_false, Bool.false_eq_true,
    not_false_eq_true, Bool.false_eq_true, if_false, mul_one, mul_neg_one]
  rw [show -a + -b = -(a+b) by ring, show -a + b = -(a-b) by ring, ← sub_eq_add_neg]
  push_cast
  simp only [Complex.cos]
  ring

private theorem split_sum (f : Cube (n+1) × Cube (n+1) → ℂ) :
    ∑ p, f p = ∑ c : Bool, ∑ d : Bool, ∑ q : Cube n × Cube n, f ((c,q.1), (d,q.2)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_cube, sum_add_distrib, Fintype.sum_bool, Fintype.sum_prod_type]


private theorem wave_power (ρ a b : ℝ) (n : ℕ) :
    ∑ p : Cube n × Cube n, wave ρ a b p.1 p.2 =
      ((((1+ρ)/2 * Real.cos (a+b) + (1-ρ)/2 * Real.cos (a-b))^n : ℝ) : ℂ) := by
  induction n with
  | zero =>
    rw [Fintype.sum_prod_type, sum_zero, sum_zero]
    simp [wave, wt, condP, signSum]
  | succ n ih =>
    rw [split_sum]
    simp_rw [wave_step, ← Finset.mul_sum, ih, ← Finset.sum_mul, steps, pow_succ', ofReal_mul]

/-- The joint transform is the nth power of the transform of one sign
pair. Both coordinates have scale 1/√n. -/
theorem law_transform (ρ : ℝ) (hr : |ρ| ≤ 1) (n : ℕ) (t : Fin 2 → ℝ) :
    GP.Smoothing.transform (law ρ n) t =
      ((((1+ρ)/2 * Real.cos ((t 0+t 1)/Real.sqrt n) +
        (1-ρ)/2 * Real.cos ((t 0-t 1)/Real.sqrt n))^n : ℝ) : ℂ) := by
  rw [GP.Smoothing.transform, integral_law ρ hr, add_div (t 0) (t 1), sub_div (t 0) (t 1), ← wave_power]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  rw [Complex.real_smul, wave, Fin.sum_univ_two]
  simp only [scaled, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 4
  all_goals ring

end
end GP.Covariance
