import GeometricPriceLean.IQPWitness

/-!
# Total variation at variance one quarter

Both laws are specified on all bounded half-open intervals, a determining
class for probability measures on the real line. The witness set is a
disjoint union of four reflected pairs of such intervals.
-/

namespace GP.Variation
open MeasureTheory Set

noncomputable section

/-- Normalizer for the two unnormalized primitives. -/
def Z : ℝ := Real.sqrt (2 * Real.pi)

/-- Intervals of the law with density x² exp(-x²/2) / Z. -/
def IsTarget (P : Measure ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → P.real (Ioc a b) = (Witness.W b - Witness.W a) / Z

/-- Conditional on shift t, twice the centered coordinate is standard
normal. Integrating over shifts gives the interval law of the mixture. -/
def IsMixture (Q ν : Measure ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → Q.real (Ioc a b) =
    (∫ t, Shape.seg Tail.primitive a b t ∂ν) / Z

/-- Supremum of the absolute probability difference over measurable events. -/
def tv (P Q : Measure ℝ) : ℝ :=
  sSup {r : ℝ | ∃ A : Set ℝ, MeasurableSet A ∧ r = |P.real A - Q.real A|}

def shells (a b : ℝ) : Set ℝ := Ioc a b ∪ Ioc (-b) (-a)

def event : Set ℝ := shells 0.440 1.271 ∪ shells 1.559 2.240 ∪
  shells 2.508 3.189 ∪ shells 3.476 4.252

theorem event_le_tv (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set ℝ} (hA : MeasurableSet A) :
    P.real A - Q.real A ≤ tv P Q := by
  refine (le_abs_self _).trans (le_csSup ?_ ⟨A, hA, rfl⟩)
  refine ⟨1, ?_⟩
  rintro _ ⟨B, _, rfl⟩
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
    (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩

theorem shells_measurable (a b : ℝ) : MeasurableSet (shells a b) :=
  measurableSet_Ioc.union measurableSet_Ioc

theorem event_measurable : MeasurableSet event :=
  (((shells_measurable _ _).union (shells_measurable _ _)).union
    (shells_measurable _ _)).union (shells_measurable _ _)

theorem shells_disjoint {a b c d : ℝ} (ha : 0 ≤ a) (hc : b ≤ c) :
    Disjoint (shells a b) (shells c d) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp only [mem_Ioc] at hx hy <;> linarith

theorem split_shells (P : Measure ℝ) [IsProbabilityMeasure P] {a b : ℝ} (ha : 0 ≤ a) :
    P.real (shells a b) = P.real (Ioc a b) + P.real (Ioc (-b) (-a)) := by
  apply measureReal_union _ measurableSet_Ioc
  exact Ioc_disjoint_Ioc.mpr ((min_le_right _ _).trans
    ((neg_nonpos.mpr ha).trans (ha.trans (le_max_left _ _))))

/-- Additivity applies to these four pairs because every pair of
distinct shells is disjoint. -/
theorem event_split (P : Measure ℝ) [IsProbabilityMeasure P] :
    P.real event = P.real (shells 0.440 1.271) + P.real (shells 1.559 2.240) +
      P.real (shells 2.508 3.189) + P.real (shells 3.476 4.252) := by
  have hd₁ : Disjoint (shells 0.440 1.271) (shells 1.559 2.240) := by
    apply shells_disjoint <;> norm_num
  have hd₂ : Disjoint (shells 0.440 1.271 ∪ shells 1.559 2.240)
      (shells 2.508 3.189) := by
    rw [Set.disjoint_union_left]
    constructor <;> apply shells_disjoint <;> norm_num
  have hd₃ : Disjoint (shells 0.440 1.271 ∪ shells 1.559 2.240 ∪ shells 2.508 3.189)
      (shells 3.476 4.252) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply shells_disjoint <;> norm_num
  rw [event, measureReal_union hd₃ (shells_measurable _ _),
    measureReal_union hd₂ (shells_measurable _ _), measureReal_union hd₁ (shells_measurable _ _)]

theorem W_neg (x : ℝ) : Witness.W (-x) = -Witness.W x := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
    (fun t => t ^ 2 * Real.exp (-(t^2) / 2))
  simp only [neg_sq, neg_zero] at h
  unfold Witness.W
  rw [h, intervalIntegral.integral_symm (0 : ℝ) (-x), neg_neg]

variable {P Q ν : Measure ℝ}

theorem target_shells [IsProbabilityMeasure P] (hP : IsTarget P)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    P.real (shells a b) = 2 * (Witness.W b - Witness.W a) / Z := by
  rw [split_shells P ha, hP a b hab, hP _ _ (neg_le_neg hab), W_neg, W_neg]
  ring

theorem target_event [IsProbabilityMeasure P] (hP : IsTarget P) :
    P.real event = Witness.targetMass / Z := by
  rw [event_split, target_shells hP (by norm_num) (by norm_num),
    target_shells hP (by norm_num) (by norm_num), target_shells hP (by norm_num) (by norm_num),
    target_shells hP (by norm_num) (by norm_num)]
  unfold Witness.targetMass Witness.pair
  norm_num
  ring

theorem seg_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℝ) :
    Integrable (Shape.seg Tail.primitive a b) ν := by
  have hc : Continuous (Shape.seg Tail.primitive a b) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (Shape.seg_deriv (f' := Shape.density) Witness.deriv_primitive a b t).continuousAt)
  apply (integrable_const (4 : ℝ)).mono' hc.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, Shape.seg]
  exact (abs_sub _ _).trans ((add_le_add (Witness.primitive_bounded _)
    (Witness.primitive_bounded _)).trans (by norm_num))

theorem band_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℝ) :
    Integrable (Shape.band Tail.primitive a b) ν :=
  (seg_integrable ν a b).add (seg_integrable ν (-b) (-a))

theorem mixture_shells [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hQ : IsMixture Q ν) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Q.real (shells a b) = (∫ t, Shape.band Tail.primitive a b t ∂ν) / Z := by
  rw [split_shells Q ha, hQ a b hab, hQ _ _ (neg_le_neg hab), ← add_div,
    ← integral_add (seg_integrable ν a b) (seg_integrable ν (-b) (-a))]
  rfl

theorem mixture_event [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hQ : IsMixture Q ν) :
    Q.real event = (∫ t, Witness.shiftedMass t ∂ν) / Z := by
  rw [event_split, mixture_shells hQ (by norm_num) (by norm_num),
    mixture_shells hQ (by norm_num) (by norm_num), mixture_shells hQ (by norm_num) (by norm_num),
    mixture_shells hQ (by norm_num) (by norm_num), ← add_div, ← add_div, ← add_div]
  have h₁ := band_integrable ν 0.440 1.271
  have h₂ := band_integrable ν 1.559 2.240
  have h₃ := band_integrable ν 2.508 3.189
  have h₄ := band_integrable ν 3.476 4.252
  erw [← integral_add h₁ h₂, ← integral_add (h₁.add h₂) h₃,
    ← integral_add ((h₁.add h₂).add h₃) h₄]
  rfl

/-- Uniform event separation, for arbitrary probability measures on the
real line satisfying the specified interval laws. -/
theorem tv_lower [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hP : IsTarget P) (hQ : IsMixture Q ν) : 0.01302 < tv P Q := by
  refine lt_of_lt_of_le ?_ (event_le_tv P Q event_measurable)
  rw [target_event hP, mixture_event hQ, ← sub_div]
  exact Witness.eight_interval_gap ν

/-- The set over which the approximation problem at variance 1/4 takes
its infimum. Neither the shift distribution nor its support is restricted. -/
def admissible (P : Measure ℝ) : Set ℝ :=
  {r | ∃ Q ν : Measure ℝ, IsProbabilityMeasure Q ∧ IsProbabilityMeasure ν ∧
    IsMixture Q ν ∧ r = tv P Q}

def deltaQuarter (P : Measure ℝ) : ℝ := sInf (admissible P)

/-- The numerical margin is uniform, so taking the infimum still gives
a strict gap above 0.013. Nonemptiness rules out the empty infimum. -/
theorem deltaQuarter_gt [IsProbabilityMeasure P] (hP : IsTarget P)
    (hne : (admissible P).Nonempty) : 0.013 < deltaQuarter P := by
  refine lt_of_lt_of_le (by norm_num : (0.013 : ℝ) < 0.01302) (le_csInf hne ?_)
  rintro _ ⟨Q, ν, hQ, hν, hm, rfl⟩
  exact (tv_lower hP hm).le

end

end GP.Variation
