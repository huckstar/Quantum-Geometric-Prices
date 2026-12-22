
import GeometricPriceLean.IQPUniformCF
import GeometricPriceLean.IQPPhaseLaw
import GeometricPriceLean.IQPReference
import GeometricPriceLean.IQPCollision
import GeometricPriceLean.IQPSingle

/-! Joint Gaussian comparison for a one-layer IQP circuit and a fixed
translate of its input. The public signs and the output are arbitrary.
The estimate includes singular limits, in particular a zero translate. -/

namespace GP.Pair
open GP.Cubic GP.Single GP.Adaptive GP.Paths GP.Moments GP.Fibers
open GP.Characteristic GP.Smoothing MeasureTheory Finset
open scoped BigOperators
noncomputable section

variable {m : ℕ} (p : Site m → Bit) (b : Tape m) (y : Site m)

def shift (x : Site m) : Bit := p x + row (cube x) b

def weights : Fin 2 → Site m → ℝ := ![vec p y, vec (shift p b) y]

def values (X : Tape m) : Fin 2 → ℝ := ![amp p X y, amp p (X+b) y]

def law : Measure (Fin 2 → ℝ) := (PhaseLaw.uniform m).map (values p b y)

instance law_probability : IsProbabilityMeasure (law p b y) :=
  isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

theorem shift_vec (x : Site m) :
    vec (shift p b) y x = vec p y x * paritySign (row (cube x) b) := by
  rw [vec, shift, sign_add, vec, mul_assoc]

theorem shift_amp (X : Tape m) : amp p (X+b) y = amp (shift p b) X y := by
  unfold amp sumPhase
  apply sum_congr rfl
  intro x _
  rw [map_add, sign_add, shift_vec]
  ring

theorem values_eq (X : Tape m) (i : Fin 2) :
    values p b y X i = sumPhase (weights p b y i) X := by
  fin_cases i
  · rfl
  · exact shift_amp p b y X

theorem law_eq : law p b y = PhaseLaw.law (weights p b y) := by
  unfold law PhaseLaw.law
  exact congrArg (PhaseLaw.uniform m).map (funext fun X => funext (values_eq p b y X))

theorem weights_norm (i : Fin 2) : ∑ x, weights p b y i x ^ 2 = 1 := by
  fin_cases i
  · exact vec_norm p y
  · exact vec_norm (shift p b) y

theorem weights_bound (u : ℝ) (i : Fin 2) (x : Site m) :
    |weights p b y i x| ≤ flatBound m (u^10) := by
  have hs : weights p b y i x ^ 2 = 1 / (Fintype.card (Site m) : ℝ) := by
    fin_cases i
    · exact vec_sq p y x
    · exact vec_sq (shift p b) y x
  rw [← Real.sqrt_sq_eq_abs, hs, site_card, Real.sqrt_div (by norm_num),
    Real.sqrt_one, Nat.cast_pow, Nat.cast_ofNat, flatBound]
  exact div_le_div_of_nonneg_right (Real.one_le_rpow (by norm_num) (by positivity))
    (by positivity)

/-- The two coefficient rows have inner product equal to the cubic bias. -/
theorem correlation : ∑ x, weights p b y 0 x * weights p b y 1 x = singleBias b := by
  rw [singleBias, Fintype.expect_eq_sum_div_card, Finset.sum_div]
  apply sum_congr rfl
  intro x _
  change vec p y x * vec (shift p b) y x = _
  rw [shift_vec, ← mul_assoc, ← sq, vec_sq]
  ring

def variance (b : Tape m) (ω : Fin 2 → ℝ) : ℝ :=
  ω 0 ^ 2 + ω 1 ^ 2 + 2 * ω 0 * ω 1 * singleBias b

theorem variance_eq (ω : Fin 2 → ℝ) :
    ∑ x, GP.Box.combine (weights p b y) ω x ^ 2 = variance b ω := by
  let a := weights p b y
  have h (x : Site m) : GP.Box.combine a ω x ^ 2 =
      ω 0 ^ 2 * a 0 x ^ 2 + ω 1 ^ 2 * a 1 x ^ 2 +
        (2 * ω 0 * ω 1) * (a 0 x * a 1 x) := by
    rw [GP.Box.combine, Fin.sum_univ_two]
    ring
  change ∑ x, GP.Box.combine a ω x ^ 2 = _
  simp_rw [h, sum_add_distrib, ← Finset.mul_sum]
  simp only [a, weights_norm, correlation, mul_one, variance]

theorem bias_abs : |singleBias b| ≤ 1 := by
  have h : ∀ x : Site m, |paritySign (row (cube x) b)| = 1 := by
    intro x
    rw [← Real.sqrt_sq_eq_abs, sign_sq, Real.sqrt_one]
  rw [singleBias, Fintype.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  simp_rw [h, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact div_le_one_of_le₀ le_rfl (by positivity)

theorem variance_nonneg (ω : Fin 2 → ℝ) : 0 ≤ variance b ω := by
  rw [← variance_eq (fun _ => 0) b (fun _ => 0)]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

/-- Every reference projection is Gaussian with the stated variance. -/
theorem gaussian_projection (ω : Fin 2 → ℝ) :
    (Reference.law (weights p b y)).map (fun z => ∑ i, ω i * z i) =
    ProbabilityTheory.gaussianReal 0 ⟨variance b ω, variance_nonneg b ω⟩ :=
  Reference.projection _ _ _ (variance_eq p b y ω)

theorem gaussian_transform (ω : Fin 2 → ℝ) :
    transform (Reference.law (weights p b y)) ω = normalCF (variance b ω) := by
  rw [Reference.transform_law, variance_eq]

/-- Uniform characteristic-function error for the actual scores
at X and X+b. The same tape X is used in both coordinates. -/
theorem uniform_cf (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m)
    (ω : Fin 2 → ℝ) (hw : ∀ i, |ω i| ≤ u^5) :
    ‖transform (law p b y) ω -
      normalCF (ω 0 ^ 2 + ω 1 ^ 2 + 2 * ω 0 * ω 1 * singleBias b)‖ ≤
    Real.exp (-(u^20)) := by
  have hd : (Fintype.card (Fin 2) : ℝ) ≤ u := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  rw [law_eq, PhaseLaw.transform]
  have he := GP.Box.uniform_cf u hu hm hd (weights p b y) (weights_norm p b y)
    (weights_bound p b y u) ω hw
  rw [variance_eq] at he
  exact he

theorem compare (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m)
    (ω : Fin 2 → ℝ) (hw : ∀ i, |ω i| ≤ u^5) :
    ‖transform (law p b y) ω - transform (Reference.law (weights p b y)) ω‖ ≤
    Real.exp (-(u^20)) := by
  rw [gaussian_transform]
  exact uniform_cf p b y u hu hm ω hw


/-- Band events for either a single coordinate or the full pair. -/
def band (S : Finset (Fin 2)) : Set (Fin 2 → ℝ) := {z | ∀ i ∈ S, |z i| ≤ 1}

theorem band_measurable (S : Finset (Fin 2)) : MeasurableSet (band S) := by
  have he : band S = ⋂ i ∈ S, {z : Fin 2 → ℝ | |z i| ≤ 1} := by ext; simp [band]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply i).abs measurable_const

theorem mass (s : Set (Fin 2 → ℝ)) (hs : MeasurableSet s) :
    (law p b y).real s = 𝔼 X, s.indicator (1 : (Fin 2 → ℝ) → ℝ) (values p b y X) := by
  rw [← integral_indicator_one hs, law, integral_map (measurable_of_countable _).aemeasurable
    (measurable_one.indicator hs).aestronglyMeasurable, PhaseLaw.uniform,
    integral_smul_measure, integral_count, Fintype.expect_eq_sum_div_card]
  simp [div_eq_mul_inv, mul_comm]

theorem hit (X : Tape m) : Fixed.hit (Single.law p) X y =
    if |amp p X y| ≤ 1 then (1 : ℝ) else 0 := by
  have hc : (0:ℝ) < Fintype.card (Site m) := by positivity
  simp only [Fixed.hit, Fixed.score, Single.law, mul_div_cancel₀ _ hc.ne', sq_le_one_iff_abs_le_one]

theorem marginal :
    (law p b y).real (band {0}) = 𝔼 X, Fixed.hit (Single.law p) X y := by
  rw [mass _ _ _ _ (band_measurable _)]
  refine expect_congr rfl ?_
  intro X _
  simp [Set.indicator, band, values, hit]

theorem joint :
    (law p b y).real (band univ) =
    𝔼 X, Fixed.hit (Single.law p) X y * Fixed.hit (Single.law p) (X+b) y := by
  rw [mass _ _ _ _ (band_measurable _)]
  refine expect_congr rfl ?_
  intro X _
  by_cases h : |amp p X y| ≤ 1 <;>
    simp [Set.indicator, band, Fin.forall_fin_two, values, hit, h]

def centered (μ : Measure (Fin 2 → ℝ)) (q : ℝ) :=
  μ.real (band univ) - 2 * q * μ.real (band {0}) + q^2

theorem centered_eq (q : ℝ) : centered (law p b y) q =
    𝔼 X, (Fixed.hit (Single.law p) X y - q) * (Fixed.hit (Single.law p) (X+b) y - q) := by
  have h : (𝔼 X, Fixed.hit (Single.law p) (X+b) y) = 𝔼 X, Fixed.hit (Single.law p) X y :=
    Fintype.expect_equiv (Equiv.addRight b) _ _ (fun _ => rfl)
  simp_rw [centered, joint, marginal, sub_mul, mul_sub, expect_sub_distrib, ← expect_mul,
    ← mul_expect, Fintype.expect_const, h]
  ring

theorem pair_score (q : ℝ) :
    Fixed.pairScore (Single.law p) q b = 𝔼 z, centered (law p b z) q := by
  simp_rw [centered_eq, Fixed.pairScore]
  rw [expect_comm]

end
end GP.Pair
