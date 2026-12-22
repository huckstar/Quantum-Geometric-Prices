import GeometricPriceLean.IQPAdaptive
import GeometricPriceLean.IQPCells

/-!
# A common test for adaptive sampling

This is the finite clipping argument in "One test for all transcripts".
The input is uniform on a finite binary vector space. Each random tape
selects a finite adaptive tree of binary linear queries. Each transcript
can choose a different entry in a common list of checks.

The hypotheses of the final bound are explicit. In particular the
coset comparison and the existence of a suitable entry at each leaf
are inputs to this argument. No Gaussian approximation is assumed
implicitly. The failure term is evaluated against independent uniform
inputs and labels, without assuming the sampler rarely fails a check.
-/

noncomputable section

namespace GP.Lower

open GP.Adaptive GP.Cells
open scoped Classical

variable {E Y I Ω : Type*}

/-- Keep a test score only if all checks pass. -/
def clip (ok : I → E → Y → Prop) (g : E → Y → ℝ) (x : E) (y : Y) : ℝ :=
  if ∀ i, ok i x y then g x y else 0

/-- Indicator of the union of the failure events. -/
def miss (ok : I → E → Y → Prop) (x : E) (y : Y) : ℝ :=
  if ∀ i, ok i x y then 0 else 1

theorem clip_range {g : E → Y → ℝ} (hg : ∀ x y, 0 ≤ g x y ∧ g x y ≤ 1)
    (ok : I → E → Y → Prop) (x : E) (y : Y) :
    0 ≤ clip ok g x y ∧ clip ok g x y ≤ 1 := by
  unfold clip
  split
  · exact hg _ _
  · exact ⟨le_rfl, zero_le_one⟩

section Transcripts

variable [AddCommGroup E] [Module (ZMod 2) E]
variable {g : E → Y → ℝ} {ok : I → E → Y → Prop} {U : I → Finset E} {B : ℝ}

/-- The selected check is invariant along its own directions. No
translation invariance of the intersection of all checks is required. -/
structure Comparison (g : E → Y → ℝ) (ok : I → E → Y → Prop)
    (U : I → Finset E) (B : ℝ) : Prop where
  bounded : ∀ x y, 0 ≤ g x y ∧ g x y ≤ 1
  nonneg : 0 ≤ B
  nonempty : ∀ i, (U i).Nonempty
  stable : ∀ i x y d, d ∈ U i → (ok i (x + d) y ↔ ok i x y)
  localBound : ∀ i x y, ok i x y →
    ∑ d ∈ U i, g (x + d) y ≤ ∑ _d ∈ U i, B

/-- Every realized leaf can select a comparison supported on directions
annihilated by its queried linear forms. -/
def Covers (U : I → Finset E) (t : Strategy (ZMod 2) E Y) : Prop :=
  ∀ x, ∃ i, ∀ d ∈ U i, d ∈ (t.space x).dualCoannihilator

omit [Module (ZMod 2) E] in
theorem coset_bound (c : Comparison g ok U B) (i : I) (x : E) (y : Y) :
    ∑ d ∈ U i, clip ok g (x + d) y ≤ ∑ _d ∈ U i, B := by
  by_cases h : ok i x y
  · refine le_trans ?_ (c.localBound i x y h)
    refine Finset.sum_le_sum ?_
    intro d _
    unfold clip
    split
    · exact le_rfl
    · exact (c.bounded _ _).1
  · refine Finset.sum_le_sum ?_
    intro d hd
    have hf : ¬ ∀ j, ok j (x + d) y := fun a => h ((c.stable i x y d hd).mp (a i))
    rw [clip, if_neg hf]
    exact c.nonneg

variable [Fintype E]

/-- Sum the coset estimates over one actual adaptive leaf. Translation
permutes its inputs and the output is constant throughout the leaf. -/
theorem leaf_bound (c : Comparison g ok U B) (t : Strategy (ZMod 2) E Y)
    (x : E) (i : I) (hd : ∀ d ∈ U i, d ∈ (t.space x).dualCoannihilator) :
    ∑ z ∈ t.cell x, clip ok g z (t.output z) ≤ ∑ _z ∈ t.cell x, B := by
  have shift (d : E) (h : d ∈ U i) :
      ∑ z ∈ t.cell x, clip ok g (z + d) (t.output x) =
        ∑ z ∈ t.cell x, clip ok g z (t.output z) := by
    calc
      _ = ∑ z ∈ t.cell x, clip ok g z (t.output x) := by
        exact Finset.sum_equiv (Equiv.addRight d)
          (fun z => (t.cell_translation x z d (hd d h)).symm) (fun _ _ => rfl)
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro z hz
        have hz' : t.transcript z = t.transcript x := (Finset.mem_filter.mp hz).2
        rw [t.output_eq_of_transcript_eq x z hz']
  have h := Finset.sum_le_sum (s := t.cell x)
    (fun z _ => coset_bound c i z (t.output x))
  rw [Finset.sum_comm, Finset.sum_comm (s := t.cell x)] at h
  rw [Finset.sum_congr (s₁ := U i) rfl shift] at h
  have hp : 0 < ((U i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (c.nonempty i))
  rw [Finset.sum_const, Finset.sum_const (s := U i), nsmul_eq_mul, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left h hp

/-- A single clipped test works across all leaves of a fixed tape. -/
theorem tape_bound (c : Comparison g ok U B) (t : Strategy (ZMod 2) E Y)
    (cover : Covers U t) :
    ∑ z, clip ok g z (t.output z) ≤ ∑ _z : E, B := by
  let S := (Finset.univ : Finset E).image t.transcript
  have hm : ∀ z ∈ Finset.univ, t.transcript z ∈ S :=
    fun z hz => Finset.mem_image_of_mem _ hz
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun z => clip ok g z (t.output z)),
      ← Finset.sum_fiberwise_of_maps_to hm (fun _ => B)]
  refine Finset.sum_le_sum ?_
  intro a ha
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨i, hi⟩ := cover x
  exact leaf_bound c t x i hi

end Transcripts

section RandomTapes

variable [AddCommGroup E] [Module (ZMod 2) E] [Fintype Ω] [Fintype Y]
variable {g : E → Y → ℝ} {ok : I → E → Y → Prop} {U : I → Finset E} {B : ℝ}

/-- The output law averages over the entire random tape before TV is taken. -/
def law (μ : Ω → ℝ) (t : Ω → Strategy (ZMod 2) E Y) (x : E) (y : Y) : ℝ :=
  ∑ r, μ r * (if (t r).output x = y then 1 else 0)

theorem law_sum (μ : Ω → ℝ) (hm : ∑ r, μ r = 1)
    (t : Ω → Strategy (ZMod 2) E Y) (x : E) :
    ∑ y, law μ t x y = 1 := by
  unfold law
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hm]

theorem law_test (μ : Ω → ℝ) (t : Ω → Strategy (ZMod 2) E Y)
    (f : E → Y → ℝ) (x : E) :
    ∑ y, f x y * law μ t x y = ∑ r, μ r * f x ((t r).output x) := by
  unfold law
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro r _
  simp [mul_ite, mul_comm]

variable [Fintype E]

theorem randomized_bound (c : Comparison g ok U B)
    (μ : Ω → ℝ) (hμ : ∀ r, 0 ≤ μ r) (hm : ∑ r, μ r = 1)
    (t : Ω → Strategy (ZMod 2) E Y) (cover : ∀ r, Covers U (t r)) :
    ∑ x, ∑ y, clip ok g x y * law μ t x y ≤ ∑ _x : E, B := by
  simp_rw [law_test]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ r, μ r * ∑ _x : E, B := by
      refine Finset.sum_le_sum ?_
      intro r _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (tape_bound c (t r) (cover r)) (hμ r)
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

/-- Lower bound for the actual mixture of adaptive samplers, with a
single test depending only on the input and label. -/
theorem clipped_test_bound (c : Comparison g ok U B)
    (μ : Ω → ℝ) (hμ : ∀ r, 0 ≤ μ r) (hm : ∑ r, μ r = 1)
    (t : Ω → Strategy (ZMod 2) E Y) (cover : ∀ r, Covers U (t r))
    (P : E → Y → ℝ) (hp : ∀ x, ∑ y, P x y = 1) :
    (∑ x, ∑ y, clip ok g x y * P x y) - (∑ _x : E, B) ≤
      ∑ x, tv (P x) (law μ t x) := by
  refine le_trans (sub_le_sub_left (randomized_bound c μ hμ hm t cover) _) ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum ?_
  intro x _
  exact test_gap_le_tv (P x) (law μ t x) (clip ok g x)
    ((hp x).trans (law_sum μ hm t x).symm) (clip_range c.bounded ok x)

end RandomTapes

section Loss

variable [Fintype E] [Fintype Y]

/-- The failure penalty before division by the number of inputs. Since
P(x,y) is the conditional probability, dividing this expression by |E|
gives the square root of the uniform second moment of |Y| P(x,y) times
the uniform failure probability, both under uniform independent x and y. -/
def penalty (P : E → Y → ℝ) (ok : I → E → Y → Prop) : ℝ :=
  Real.sqrt (∑ x, ∑ y, P x y ^ 2) * Real.sqrt (∑ x, ∑ y, miss ok x y)

theorem clipping_loss (P g : E → Y → ℝ) (ok : I → E → Y → Prop)
    (hp : ∀ x y, 0 ≤ P x y) (hg : ∀ x y, g x y ≤ 1) :
    (∑ x, ∑ y, g x y * P x y) - penalty P ok ≤
      ∑ x, ∑ y, clip ok g x y * P x y := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (E × Y))
    (fun p => P p.1 p.2) (fun p => miss ok p.1 p.2)
  have sq (x : E) (y : Y) : miss ok x y ^ 2 = miss ok x y := by
    unfold miss
    split <;> simp
  simp only [Fintype.sum_prod_type, sq] at cs
  rw [sub_le_comm, ← Finset.sum_sub_distrib]
  refine le_trans ?_ cs
  refine Finset.sum_le_sum ?_
  intro x _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum ?_
  intro y _
  by_cases h : ∀ i, ok i x y
  · simp [clip, miss, h]
  · simp only [clip, miss, if_neg h, zero_mul, sub_zero, mul_one]
    exact mul_le_of_le_one_left (hp x y) (hg x y)

end Loss

/-- Uniform-input mean, used for both ideal test score and TV error. -/
def mean [Fintype E] (f : E → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card E

/-- Finite common-test inequality. Conditioned on the local comparisons
and coverage at each realized leaf, the average TV error is at least
the ideal test expectation minus the clipping penalty and the common
coset bound. No bound on the failure probability under the sampler
appears in this inequality. -/
theorem adaptive_common_test [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype Ω] [Fintype E] [Fintype Y]
    {g : E → Y → ℝ} {ok : I → E → Y → Prop} {U : I → Finset E} {B : ℝ}
    (c : Comparison g ok U B)
    (μ : Ω → ℝ) (hμ : ∀ r, 0 ≤ μ r) (hm : ∑ r, μ r = 1)
    (t : Ω → Strategy (ZMod 2) E Y) (cover : ∀ r, Covers U (t r))
    (P : E → Y → ℝ) (hp : ∀ x, ∑ y, P x y = 1) (hn : ∀ x y, 0 ≤ P x y) :
    mean (fun x => ∑ y, g x y * P x y) - penalty P ok / Fintype.card E - B ≤
      mean (fun x => tv (P x) (law μ t x)) := by
  have h₁ := clipping_loss P g ok hn (fun x y => (c.bounded x y).2)
  have h₂ := clipped_test_bound c μ hμ hm t cover P hp
  have hc : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold mean
  rw [← sub_div, sub_le_iff_le_add, div_add' _ _ _ hc.ne', div_le_div_iff_of_pos_right hc]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₂
  linarith only [h₁,h₂]

end GP.Lower
