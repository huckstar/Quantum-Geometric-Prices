import GeometricPriceLean.IQPMulti
import GeometricPriceLean.IQPGuess

/-! Exact finite laws for an arbitrary number of layers. -/
namespace GP.Multi
open MeasureTheory Finset GP.Cubic GP.Adaptive GP.Paths GP.Moments GP.Characteristic GP.Smoothing
open GP.Ideal (first clip)
open GP.Pair (band band_measurable centered)
open GP.Guess (uniform uniform_sum)
open GP.Cells (tv)
open scoped BigOperators ENNReal
noncomputable section

variable {m n : ℕ} (a : Public m n) (b : Input m n) (y : Site m)

def values (X : Input m n) : Fin 2 → ℝ := ![score a X y, score a (X+b) y]

def source (m n : ℕ) : Measure (Input m n) :=
  (Fintype.card (Input m n) : ℝ≥0∞)⁻¹ • Measure.count

instance source_probability (m n : ℕ) : IsProbabilityMeasure (source m n) where
  measure_univ := by
    rw [source, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    simpa using ENNReal.inv_mul_cancel (a := (Fintype.card (Input m n) : ℝ≥0∞))
      (by positivity) (by finiteness)

def law : Measure (Fin 2 → ℝ) := (source m n).map (values a b y)

instance law_probability : IsProbabilityMeasure (law a b y) :=
  isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

def rows (is : List (Fin n)) (j : Fin n) (X : Input m n) : Fin 2 → Site m → ℝ :=
  ![fun x => Single.vec (a j) y x * pref a is X x,
    fun x => Single.vec (Pair.shift (a j) (b j)) y x * pref a is (X+b) x]

theorem rows_norm (is : List (Fin n)) (j : Fin n) (X : Input m n) (i : Fin 2) :
    ∑ x, rows a b y is j X i x ^ 2 = 1 := by
  have hc : (0:ℝ) < Fintype.card (Site m) := by positivity
  fin_cases i <;> simp [rows, mul_pow, Single.vec_sq, ← Finset.mul_sum, pref_norm, hc.ne']

theorem rows_apply (is : List (Fin n)) (j : Fin n) (X : Input m n)
    (h : (List.finRange n).reverse = j::is) (i : Fin 2) :
    values a b y X i = sumPhase (rows a b y is j X i) (X j) := by
  have e (Z : Input m n) : score a Z y = pref a (j::is) Z y := by
    unfold score pref
    rw [h]
  fin_cases i
  · exact (e X).trans (pref_cons a is j X y)
  · change score a (X+b) y =
      sumPhase (fun x => Single.vec (Pair.shift (a j) (b j)) y x * pref a is (X+b) x) (X j)
    rw [e, pref_cons, Pi.add_apply]
    unfold sumPhase
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [Pair.shift_vec, map_add, sign_add]
    ring

theorem transform_eq (is : List (Fin n)) (j : Fin n) (hj : j ∉ is)
    (h : (List.finRange n).reverse = j::is) (ω : Fin 2 → ℝ) :
    transform (law a b y) ω =
      𝔼 X, phaseCF (GP.Box.combine (rows a b y is j X) ω) := by
  let f (X : Input m n) (Y : Tape m) :=
    Complex.exp ((sumPhase (GP.Box.combine (rows a b y is j X) ω) Y : ℂ) * Complex.I)
  have hf (X Z : Input m n) (hz : ∀ i ∈ is, X i = Z i) : f X = f Z := by
    have hshift : ∀ i ∈ is, (X+b) i = (Z+b) i := by
      intro i hi
      simp [hz i hi]
    unfold f rows
    rw [pref_congr a is hz, pref_congr a is hshift]
  have hcf (X : Input m n) :
      phaseCF (GP.Box.combine (rows a b y is j X) ω) = 𝔼 Y, f X Y := by
    rw [Fintype.expect_eq_sum_div_card]; rfl
  simp_rw [hcf]
  rw [← fresh_avg is j hj f hf, transform, law,
    integral_map (measurable_of_countable _).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    source, integral_smul_measure, integral_count, Fintype.expect_eq_sum_div_card]
  simp only [rows_apply a b y is j _ h, PhaseLaw.project]
  simp [f, Complex.real_smul, div_eq_mul_inv, mul_comm]

theorem mass (s : Set (Fin 2 → ℝ)) (hs : MeasurableSet s) :
    (law a b y).real s = 𝔼 X, s.indicator (1 : (Fin 2 → ℝ) → ℝ) (values a b y X) := by
  rw [← integral_indicator_one hs, law, integral_map (measurable_of_countable _).aemeasurable
    (measurable_one.indicator hs).aestronglyMeasurable, source,
    integral_smul_measure, integral_count, Fintype.expect_eq_sum_div_card]
  simp [div_eq_mul_inv, mul_comm]

theorem hit (X : Input m n) : Fixed.hit (prob a) X y =
    if |score a X y| ≤ 1 then (1 : ℝ) else 0 := by
  have hc : (0:ℝ) < Fintype.card (Site m) := by positivity
  simp only [Fixed.hit, Fixed.score, prob, mul_div_cancel₀ _ hc.ne', sq_le_one_iff_abs_le_one]

theorem marginal :
    (law a b y).real (band {0}) = 𝔼 X, Fixed.hit (prob a) X y := by
  rw [mass _ _ _ _ (band_measurable _)]
  refine expect_congr rfl ?_
  intro X _
  simp [Set.indicator, band, values, hit]

theorem joint :
    (law a b y).real (band univ) =
    𝔼 X, Fixed.hit (prob a) X y * Fixed.hit (prob a) (X+b) y := by
  rw [mass _ _ _ _ (band_measurable _)]
  refine expect_congr rfl ?_
  intro X _
  by_cases h : |score a X y| ≤ 1 <;>
    simp [Set.indicator, band, Fin.forall_fin_two, values, hit, h]

theorem centered_eq (q : ℝ) : centered (law a b y) q =
    𝔼 X, (Fixed.hit (prob a) X y - q) * (Fixed.hit (prob a) (X+b) y - q) := by
  have h : (𝔼 X, Fixed.hit (prob a) (X+b) y) = 𝔼 X, Fixed.hit (prob a) X y :=
    Fintype.expect_equiv (Equiv.addRight b) _ _ (fun _ => rfl)
  simp_rw [Pair.centered, joint, marginal, sub_mul, mul_sub, expect_sub_distrib, ← expect_mul,
    ← mul_expect, Fintype.expect_const, h]
  ring

theorem pair_score (q : ℝ) :
    Fixed.pairScore (prob a) q b = 𝔼 z, centered (law a b z) q := by
  simp_rw [centered_eq, Fixed.pairScore]
  rw [expect_comm]

theorem first_clip : (∫ z, clip z ∂first (law a 0 y)) =
    𝔼 X, clip (score a X y) := by
  have hc : Continuous clip := by unfold clip; fun_prop
  rw [Ideal.first, integral_map (measurable_pi_apply 0).aemeasurable hc.aestronglyMeasurable,
    law, integral_map (measurable_of_countable _).aemeasurable
      (show Continuous (fun x : Fin 2 → ℝ => clip (x 0)) by fun_prop).aestronglyMeasurable, source,
    integral_smul_measure, integral_count, Fintype.expect_eq_sum_div_card]
  simp [values, div_eq_mul_inv,mul_comm]

theorem clipped_expectation :
    (𝔼 X, Fixed.hit (prob a) X y * (score a X y)^2) =
    (first (law a 0 y)).real {x | |x| ≤ 1} - ∫ z, clip z ∂first (law a 0 y) := by
  rw [Ideal.first_probability, first_clip]
  change _ = (law a 0 y).real (Pair.band {0}) - _
  rw [marginal, ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro X _
  rw [hit,Ideal.clip]
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr h))]
    ring
  · rename_i h
    have he := lt_of_not_ge (mt (sq_le_one_iff_abs_le_one _).mp h)
    rw [max_eq_right (sub_nonpos.mpr he.le),zero_mul,sub_zero]

theorem original_eq : Fixed.original (prob a) =
    𝔼 y, 𝔼 X, Fixed.hit (prob a) X y * (score a X y)^2 := by
  rw [Fixed.original, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro X _
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [prob, mul_div_assoc]

theorem tv_eq (X : Input m n) :
    tv (prob a X) (uniform m) = 𝔼 y, clip (score a X y) := by
  have he (y : Site m) : |prob a X y - uniform m y| =
      prob a X y - uniform m y + 2 * (clip (score a X y) / Fintype.card (Site m)) := by
    rw [prob,uniform, ← sub_div,abs_div,Nat.abs_cast, clip]
    rcases le_total (score a X y ^ 2) 1 with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  simp_rw [tv, he, sum_add_distrib, sum_sub_distrib, (prob_normalized a X).2,
    uniform_sum, ← Finset.mul_sum, ← Finset.sum_div, Fintype.expect_eq_sum_div_card]
  ring

theorem tv_mean :
    (𝔼 X, tv (prob a X) (uniform m)) =
      𝔼 y, ∫ x, clip x ∂first (law a 0 y) := by
  simp_rw [tv_eq, first_clip]
  exact Finset.expect_comm _ _ _


end
end GP.Multi
