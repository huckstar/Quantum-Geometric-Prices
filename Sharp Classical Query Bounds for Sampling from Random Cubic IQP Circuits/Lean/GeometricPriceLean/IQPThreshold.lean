import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverting an IQP omission budget

The finite argument starts with two bounds on the error at explicit
integer block sizes. The analytic estimates giving these bounds are
hypotheses. The optimum, the two rounding errors and the two asymptotic
expansions are handled here. The baseline is zero in the first transition
and can be the budget d_{r,s} in a later one.
-/

namespace GP.Threshold
open Filter Asymptotics
noncomputable section

/-- Largest feasible omission budget up to cap. It is zero if no budget works.
All inversion results below include a witness to feasibility. -/
def optimum (cap : ℕ) (E : ℕ → ℝ) (δ : ℝ) : ℕ :=
  Nat.findGreatest (fun d => E d ≤ δ) cap

/-- Error only needs to be monotone in the physical range. -/
theorem invert {cap lo hi : ℕ} {E : ℕ → ℝ} {δ : ℝ}
    (mono : MonotoneOn E (Set.Iic cap)) (hcap : lo ≤ cap)
    (good : E lo ≤ δ) (bad : hi ≤ cap → δ < E hi) :
    lo ≤ optimum cap E δ ∧ optimum cap E δ < hi := by
  have hok : E (optimum cap E δ) ≤ δ :=
    Nat.findGreatest_spec (P := fun d => E d ≤ δ) hcap good
  have hle : optimum cap E δ ≤ cap := Nat.findGreatest_le cap
  refine ⟨Nat.le_findGreatest (P := fun d => E d ≤ δ) hcap good, ?_⟩
  by_contra! h
  have hhi := h.trans hle
  exact not_le_of_gt (bad hhi) ((mono hhi hle h).trans hok)

/-- The exact real-valued polynomial counts unordered triples, including
the small values 0, 1 and 2. -/
theorem cast_choose_three (n : ℕ) :
    (n.choose 3 : ℝ) = n * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  norm_num [descPochhammer_succ_right, Nat.factorial_succ]

/-- A convenient two-sided estimate for a single binomial coefficient. -/
theorem block_volume {x y : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hl : x ≤ (n : ℝ) - 2) (hu : (n : ℝ) ≤ y) :
    x ^ 3 / 6 ≤ (n.choose 3 : ℝ) ∧ (n.choose 3 : ℝ) ≤ y ^ 3 / 6 := by
  rw [cast_choose_three]
  have hn2 : 0 ≤ (n : ℝ) - 2 := hx.trans hl
  have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [pow_succ, sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul (by linarith) (by linarith) hx hn) hl hx (by positivity))
      (by norm_num)
  · rw [pow_succ, sq]
    have hy := hn.trans hu
    exact div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul hu (by linarith) hn1 hy) (by linarith) hn2 (by positivity))
      (by norm_num)

private theorem cube_difference {x y h : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 3 * h) :
    y ^ 3 - x ^ 3 ≤ 27 * h ^ 2 * (y - x) := by
  have hy0 := hx.trans hxy
  have hxx := pow_le_pow_left₀ hx hxy 2
  have hxy' := mul_le_mul_of_nonneg_right hxy hy0
  have hyy := pow_le_pow_left₀ hy0 hy 2
  rw [show y ^ 3 - x ^ 3 = (y ^ 2 + x * y + x ^ 2) * (y - x) by ring]
  exact mul_le_mul_of_nonneg_right (by linarith only [hxx, hxy', hyy]) (sub_nonneg.mpr hxy)

/-- The block size correction is small enough to give a quadratic
remainder after expanding the cube. -/
theorem log_correction {h : ℝ} (hh : 16 ≤ h) :
    0 ≤ Real.logb 2 h ∧ Real.logb 2 h ≤ h ∧ Real.logb 2 h ^ 2 ≤ 16 * h := by
  have h0 : 0 ≤ h := by linarith
  have hl : 0 ≤ Real.logb 2 h := Real.logb_nonneg (by norm_num) (by linarith)
  have h2 : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    linarith
  have hs := Real.sqrt_nonneg h
  have hi : Real.logb 2 h ≤ 4 * Real.sqrt h := by
    rw [Real.logb, div_le_iff₀ (by linarith : 0 < Real.log 2)]
    have ha := Real.log_le_self hs
    rw [Real.log_sqrt h0] at ha
    linarith only [ha, mul_le_mul_of_nonneg_left h2 hs]
  have hi2 := pow_le_pow_left₀ hl hi 2
  rw [mul_pow, Real.sq_sqrt h0] at hi2
  refine ⟨hl, ?_, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hh h0]


/-- The second term in expanding (h + log₂ h)³/6 is h² log₂ h / 2. -/
theorem cubic_expansion {h : ℝ} (hh : 16 ≤ h) :
    |(h + Real.logb 2 h) ^ 3 / 6 -
      (h ^ 3 / 6 + h ^ 2 * Real.logb 2 h / 2)| ≤ 11 * h ^ 2 := by
  obtain ⟨hl, hil, hsq⟩ := log_correction hh
  have h0 : 0 ≤ h := by linarith
  have h1 := mul_le_mul_of_nonneg_left hsq h0
  have h2 := mul_le_mul_of_nonneg_right hil (sq_nonneg (Real.logb 2 h))
  have h3 : 0 ≤ h * Real.logb 2 h ^ 2 := by positivity
  have h4 : 0 ≤ Real.logb 2 h ^ 3 := by positivity
  rw [abs_le]
  constructor <;> linarith only [h1, h2, h3, h4, sq_nonneg h]

/-- The two integer endpoints used by the constructive and converse estimates. -/
def lower (h C : ℝ) : ℕ := (⌊h + Real.logb 2 h - C⌋₊).choose 3

def upper (h C : ℝ) : ℕ := (⌈h + Real.logb 2 h + C⌉₊).choose 3

/-- Quantitative control of the full interval between the rounded binomial
coefficients. The extra three units cover flooring and the offset from
n to n − 2 in the falling factorial. -/
theorem rounded_window {h C x : ℝ} (hh : 16 ≤ h) (hC : 0 ≤ C) (hlarge : C + 3 ≤ h)
    (hlo : (lower h C : ℝ) ≤ x) (hhi : x ≤ (upper h C : ℝ)) :
    |x - (h + Real.logb 2 h) ^ 3 / 6| ≤ (9 / 2 * (C + 3)) * h ^ 2 := by
  obtain ⟨hl, hil, _⟩ := log_correction hh
  let H := h + Real.logb 2 h
  have hsmall : 0 ≤ H - (C + 3) := by dsimp [H]; linarith
  have hbig : H + (C + 3) ≤ 3 * h := by dsimp [H]; linarith
  have hpos : 0 ≤ H := by linarith
  have hd : 0 ≤ C + 3 := by linarith
  have hfloor : H - (C + 3) ≤ (⌊H - C⌋₊ : ℝ) - 2 := by
    linarith only [Nat.lt_floor_add_one (H - C)]
  have hceil : (⌈H + C⌉₊ : ℝ) ≤ H + (C + 3) := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ H + C by linarith)]
  have hleft : (H - (C + 3)) ^ 3 / 6 ≤ x :=
    (block_volume hsmall hfloor le_rfl).1.trans hlo
  have hright : x ≤ (H + (C + 3)) ^ 3 / 6 := by
    have hhceil : 0 ≤ (⌈H + C⌉₊ : ℝ) - 2 := by
      linarith [Nat.le_ceil (H + C)]
    exact hhi.trans (block_volume le_rfl hhceil hceil).2
  have left := cube_difference hsmall (sub_le_self H hd)
    (show H ≤ 3 * h by linarith)
  have right := cube_difference hpos (le_add_of_nonneg_right hd) hbig
  change |x - H ^ 3 / 6| ≤ _
  rw [abs_le]
  constructor
  · calc
      _ = -(27 * h ^ 2 * (H - (H - (C + 3)))) / 6 := by ring
      _ ≤ -(H ^ 3 - (H - (C + 3)) ^ 3) / 6 :=
        div_le_div_of_nonneg_right (neg_le_neg left) (by norm_num)
      _ = (H - (C + 3)) ^ 3 / 6 - H ^ 3 / 6 := by ring
      _ ≤ _ := sub_le_sub_right hleft _
  · calc
      _ ≤ (H + (C + 3)) ^ 3 / 6 - H ^ 3 / 6 := sub_le_sub_right hright _
      _ = ((H + (C + 3)) ^ 3 - H ^ 3) / 6 := by ring
      _ ≤ (27 * h ^ 2 * (H + (C + 3) - H)) / 6 :=
        div_le_div_of_nonneg_right right (by norm_num)
      _ = _ := by ring

/-- At finite h, the two endpoint estimates imply both versions of the
threshold with explicit constants uniform over the baseline B. -/
theorem finite_inversion {cap B : ℕ} {E : ℕ → ℝ} {δ h C : ℝ}
    (hh : 16 ≤ h) (hC : 0 ≤ C) (hlarge : C + 3 ≤ h)
    (mono : MonotoneOn E (Set.Iic cap)) (hcap : B + lower h C ≤ cap)
    (good : E (B + lower h C) ≤ δ)
    (bad : B + upper h C ≤ cap → δ < E (B + upper h C)) :
    |(optimum cap E δ : ℝ) - B - (h + Real.logb 2 h) ^ 3 / 6| ≤
      (9 / 2 * (C + 3)) * h ^ 2 ∧
    |(optimum cap E δ : ℝ) - B - (h ^ 3 / 6 + h ^ 2 * Real.logb 2 h / 2)| ≤
      (9 / 2 * (C + 3) + 11) * h ^ 2 := by
  obtain ⟨hmin, hmax⟩ := invert mono hcap good bad
  have hlo : (B : ℝ) + lower h C ≤ optimum cap E δ := by exact_mod_cast hmin
  have hhi : (optimum cap E δ : ℝ) < (B : ℝ) + upper h C := by exact_mod_cast hmax
  have hmid := rounded_window (x := (optimum cap E δ : ℝ) - B) hh hC hlarge
    (by linarith only [hlo]) (by linarith only [hhi])
  refine ⟨hmid, ?_⟩
  rw [add_mul]
  exact (abs_sub_le _ ((h + Real.logb 2 h) ^ 3 / 6) _).trans
    (add_le_add hmid (cubic_expansion hh))


/-- The double logarithm used in the one-layer theorem. -/
def h (m : ℕ) : ℝ := Real.logb 2 (Real.log m)

def H (m : ℕ) : ℝ := h m + Real.logb 2 (h m)

theorem h_tendsto : Tendsto h atTop atTop :=
  (Real.tendsto_logb_atTop (b := 2) (by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- In a one-layer instance there are m choose three coefficients. -/
def dOpt (E : ℕ → ℕ → ℝ) (δ : ℝ) (m : ℕ) : ℕ :=
  optimum (m.choose 3) (E m) δ

/-- Sharp inversion, with a possibly nonzero baseline. The two substantive
hypotheses are success at a block of size floor(H − C) and impossibility
at a block of size ceil(H + C). The latter only applies for feasible
omission counts. C is fixed before m tends to infinity. -/
theorem sharp_threshold {E : ℕ → ℕ → ℝ} {δ C : ℝ} (B : ℕ → ℕ) (hC : 0 ≤ C)
    (mono : ∀ᶠ m in atTop, MonotoneOn (E m) (Set.Iic (m.choose 3)))
    (good : ∀ᶠ m in atTop, B m + lower (h m) C ≤ m.choose 3 ∧
      E m (B m + lower (h m) C) ≤ δ)
    (bad : ∀ᶠ m in atTop, B m + upper (h m) C ≤ m.choose 3 →
      δ < E m (B m + upper (h m) C)) :
    ((fun m => (dOpt E δ m : ℝ) - B m - H m ^ 3 / 6) =O[atTop] (fun m => h m ^ 2)) ∧
    ((fun m => (dOpt E δ m : ℝ) - B m -
      (h m ^ 3 / 6 + h m ^ 2 * Real.logb 2 (h m) / 2)) =O[atTop] (fun m => h m ^ 2)) := by
  have bounds : ∀ᶠ m in atTop,
      |(dOpt E δ m : ℝ) - B m - H m ^ 3 / 6| ≤ (9 / 2 * (C + 3)) * h m ^ 2 ∧
      |(dOpt E δ m : ℝ) - B m - (h m ^ 3 / 6 + h m ^ 2 * Real.logb 2 (h m) / 2)| ≤
        (9 / 2 * (C + 3) + 11) * h m ^ 2 := by
    filter_upwards [mono, good, bad, h_tendsto.eventually_ge_atTop 16,
      h_tendsto.eventually_ge_atTop (C + 3)] with m hm hg hb h16 hc
    exact finite_inversion h16 hC hc hm hg.1 hg.2 hb
  constructor
  · apply IsBigO.of_bound (9 / 2 * (C + 3))
    filter_upwards [bounds] with m hm
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h m))] using hm.1
  · apply IsBigO.of_bound (9 / 2 * (C + 3) + 11)
    filter_upwards [bounds] with m hm
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (h m))] using hm.2

section Samplers

variable {σ : ℕ → Type*} (q : ∀ m, σ m → ℕ) (err : ∀ m, σ m → ℝ)

/-- For each size, σ m is a class of samplers. The number q m s is the
maximum number of distinct queries on any run of s. The error is measured
after averaging over its coins. -/
def eligibleErrors (m d : ℕ) : Set ℝ :=
  (err m) '' {s : σ m | d + q m s ≤ m.choose 3}

/-- Using an infimum permits general sampler classes without a separate
compactness assumption. When the minimum exists, these values coincide. -/
def bestError (m d : ℕ) : ℝ := sInf (eligibleErrors q err m d)

variable {q err}

private theorem error_bdd {m d : ℕ} (hn : ∀ s, 0 ≤ err m s) :
    BddBelow (eligibleErrors q err m d) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, _, rfl⟩
  exact hn s

private theorem error_nonempty {m d : ℕ} (hz : ∃ s, q m s = 0) (hd : d ≤ m.choose 3) :
    (eligibleErrors q err m d).Nonempty := by
  obtain ⟨s, hs⟩ := hz
  exact ⟨err m s, s, show d + q m s ≤ m.choose 3 by simpa [hs], rfl⟩

/-- Requiring more unread bits shrinks the feasible class. A zero-query
strategy ensures that every physical budget has a nonempty class. -/
theorem bestError_mono {m : ℕ} (hn : ∀ s, 0 ≤ err m s) (hz : ∃ s, q m s = 0) :
    MonotoneOn (bestError q err m) (Set.Iic (m.choose 3)) := by
  intro i _ j hj hij
  apply csInf_le_csInf (error_bdd hn) (error_nonempty hz hj)
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, (Nat.add_le_add_right hij _).trans hs, rfl⟩

/-- The first IQP transition with no baseline. Success of a specific sampler
at the lower block size and a strict uniform error bound against all samplers
at the upper block size imply both asymptotic formulas. The strict margin
may depend on m. The statement does not assume monotonicity of bestError. -/
theorem first_transition {δ C : ℝ} (hC : 0 ≤ C)
    (hn : ∀ m s, 0 ≤ err m s) (hz : ∀ m, ∃ s, q m s = 0)
    (good : ∀ᶠ m in atTop, ∃ s, lower (h m) C + q m s ≤ m.choose 3 ∧ err m s ≤ δ)
    (bad : ∀ᶠ m in atTop, ∃ t : ℝ, δ < t ∧
      ∀ s, upper (h m) C + q m s ≤ m.choose 3 → t ≤ err m s) :
    ((fun m => (dOpt (bestError q err) δ m : ℝ) - H m ^ 3 / 6)
      =O[atTop] (fun m => h m ^ 2)) ∧
    ((fun m => (dOpt (bestError q err) δ m : ℝ) -
      (h m ^ 3 / 6 + h m ^ 2 * Real.logb 2 (h m) / 2))
      =O[atTop] (fun m => h m ^ 2)) := by
  have hm : ∀ᶠ m in atTop, MonotoneOn (bestError q err m) (Set.Iic (m.choose 3)) :=
    Eventually.of_forall fun m => bestError_mono (hn m) (hz m)
  have hlo : ∀ᶠ m in atTop, 0 + lower (h m) C ≤ m.choose 3 ∧
      bestError q err m (0 + lower (h m) C) ≤ δ := by
    filter_upwards [good] with m hg
    obtain ⟨s, hq, he⟩ := hg
    rw [zero_add]
    exact ⟨Nat.le_of_add_right_le hq, (csInf_le (error_bdd (hn m)) ⟨s, hq, rfl⟩).trans he⟩
  have hhi : ∀ᶠ m in atTop, 0 + upper (h m) C ≤ m.choose 3 →
      δ < bestError q err m (0 + upper (h m) C) := by
    filter_upwards [bad] with m hb
    obtain ⟨t, ht, hull⟩ := hb
    rw [zero_add]
    intro hu
    apply ht.trans_le
    apply le_csInf (error_nonempty (hz m) hu)
    rintro _ ⟨s, hs, rfl⟩
    exact hull s hs
  simpa only [Nat.cast_zero, sub_zero] using sharp_threshold (fun _ => 0) hC hm hlo hhi

end Samplers
end
end GP.Threshold
