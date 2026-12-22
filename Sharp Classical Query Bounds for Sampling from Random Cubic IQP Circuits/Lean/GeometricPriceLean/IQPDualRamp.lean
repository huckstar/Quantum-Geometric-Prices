import GeometricPriceLean.IQPDualBase

/-! Smooth the positive part by maximizing a quadratic on the unit interval.
The maximizing ramp doubles as the separating test. -/
noncomputable section
namespace GP.DualTest
open MeasureTheory Real
variable {a : ℝ}

def ramp (a x : ℝ) := min (max (x/a) 0) 1
def phi (a x : ℝ) := ramp a x * x - a/2 * (ramp a x)^2

theorem range (a x : ℝ) : 0 ≤ ramp a x ∧ ramp a x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem variation (ha : 0 < a) (x b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    (x - a * ramp a x) * (b - ramp a x) ≤ 0 := by
  by_cases h : x ≤ 0
  · rw [ramp,max_eq_right (div_nonpos_of_nonpos_of_nonneg h ha.le),min_eq_left zero_le_one,
      mul_zero,sub_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg h hb
  have hp : 0 ≤ x/a := div_nonneg (not_le.mp h).le ha.le
  rw [ramp,max_eq_left hp]
  rcases le_total a x with h'|h'
  · rw [min_eq_right ((one_le_div ha).mpr h'),mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h') (sub_nonpos.mpr hb1)
  · rw [min_eq_left ((div_le_one ha).mpr h'),mul_div_cancel₀ _ ha.ne',sub_self,zero_mul]

theorem lipschitz (ha : 0 < a) (x y : ℝ) :
    |ramp a x - ramp a y| ≤ |x-y| / a := by
  have hx := variation ha x _ (range a y).1 (range a y).2
  have hy := variation ha y _ (range a x).1 (range a x).2
  have h : a * |ramp a x - ramp a y|^2 ≤ |x-y| * |ramp a x - ramp a y| := by
    rw [sq_abs, ← abs_mul]
    exact le_trans (by linarith only [hx,hy]) (le_abs_self _)
  rcases (abs_nonneg (ramp a x - ramp a y)).eq_or_lt with h₀|h₀
  · rw [← h₀]; positivity
  · rw [le_div_iff₀ ha,mul_comm]
    apply le_of_mul_le_mul_right _ h₀
    rwa [mul_assoc, ← sq]

theorem phi_lower (ha : 0 < a) (x b : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    b*x - a/2*b^2 ≤ phi a x := by
  unfold phi
  linarith only [variation ha x b hb hb1,mul_nonneg ha.le (sq_nonneg (b-ramp a x))]

theorem phi_nonneg (ha : 0 < a) (x : ℝ) : 0 ≤ phi a x := by
  simpa using phi_lower ha x 0 le_rfl zero_le_one

theorem phi_lin (ha : 0 < a) (x : ℝ) : phi a x ≤ ramp a x * x :=
  sub_le_self _ (by positivity)

theorem phi_le (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phi a (x-y) ≤ x := by
  refine (phi_lin ha _).trans ?_
  rw [mul_sub]
  exact (sub_le_self _ (mul_nonneg (range a _).1 hy)).trans
    (mul_le_of_le_one_left hx (range a _).2)

theorem cap_error (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max (x-y) 0 ≤ phi a (x-y) + min x a := by
  rw [add_comm,← sub_le_iff_le_add]
  have hn := phi_nonneg ha (x-y)
  have h := phi_lower ha (x-y) 1 zero_le_one le_rfl
  refine le_min ?_ ?_
  · exact (sub_le_self _ hn).trans (max_le (sub_le_self _ hy) hx)
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)

theorem increment (ha : 0 < a) (x y : ℝ) :
    phi a y ≤ phi a x + ramp a x * (y-x) + (y-x)^2/(2*a) := by
  have h : (ramp a y-ramp a x)*(y-x) - a/2*(ramp a y-ramp a x)^2 ≤
      (y-x)^2/(2*a) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (y-x - a*(ramp a y-ramp a x))]
  unfold phi
  linarith only [h, variation ha x _ (range a y).1 (range a y).2]

theorem step (ha : 0 < a) {t f z : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 10)
    (hz : 0 ≤ z) (hz' : z ≤ 10) (x : ℝ) :
    phi a (x - ((1-t)*f + t*z)) ≤ phi a (x-f) +
      t * (ramp a (x-f)*f - ramp a (x-f)*z) + 5*t^2/a*(f+z) := by
  refine (increment ha (x-f) _).trans ?_
  rw [show x - ((1-t)*f+t*z) - (x-f) = t*(f-z) by ring,mul_pow]
  have h : (f-z)^2 ≤ 10*(f+z) := by nlinarith [mul_nonneg hf hz]
  have he := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg t))
    (show 0 ≤ 2*a by positivity)
  convert add_le_add (le_refl (phi a (x-f) + ramp a (x-f) * (t * (f-z)))) he using 1
  ring

end GP.DualTest
