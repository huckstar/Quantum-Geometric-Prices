import GeometricPriceLean.IQPRounding
import GeometricPriceLean.IQPTaylor
import GeometricPriceLean.IQPTail
import GeometricPriceLean.IQPGap
import GeometricPriceLean.IQPGrid
import GeometricPriceLean.IQPShape

/-! A single event, evaluated for the target law and for every mixing
probability measure at residual variance 1/4. Units omit 1/√(2π) until
the final division. Target intervals occur in symmetric pairs. -/
namespace GP.Witness
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem endpoint_nine : Grid.endpoint 9000 0 * 10 < 13 * (Grid.scale : Int) :=
  by decide +kernel

attribute [local irreducible] Grid.endpoint Grid.terms

def W (x : ℝ) := ∫ t in (0 : ℝ)..x, t^2 * Real.exp (-(t^2)/2)
def pair (a b : ℕ) := 2 * (W (b/1000) - W (a/1000))
def targetMass := pair 440 1271 + pair 1559 2240 + pair 2508 3189 + pair 3476 4252
def shiftedMass := Shape.bands Tail.primitive

theorem deriv_primitive (x : ℝ) :
    HasDerivAt Tail.primitive (Real.exp (-(x^2)/2)) x := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(t^2)/2)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem real_endpoint (x p : ℕ) (hx : x ≤ 9000) (hp : p ≤ 2) :
    |(∫ t in (0 : ℝ)..((x:ℝ)/1000), t^p * Real.exp (-(t^2)/2)) -
     (Grid.endpoint x p : ℝ)/10^25| ≤ 1/(10:ℝ)^20 := by
  have h := Grid.endpoint_error x p hx hp
  rw [abs_sub_comm, show (Grid.scale:ℝ) = 10^25 by norm_num [Grid.scale]] at h
  simp only [← neg_div] at h
  exact h.le.trans (by norm_num)

theorem target_pair (a b : ℕ) (ha : a ≤ 9000) (hb : b ≤ 9000) :
    (Grid.targetBand a b : ℝ)/10^25 - 1/10^16 ≤ pair a b := by
  have h₁ := (abs_le.mp (real_endpoint a 2 ha le_rfl)).2
  have h₂ := (abs_le.mp (real_endpoint b 2 hb le_rfl)).1
  unfold pair W Grid.targetBand
  push_cast
  linarith only [h₁,h₂]

theorem target_lower : 1.824869 ≤ targetMass := by
  have h : 182487 * (10:ℝ)^25 < (Grid.target:ℝ) * 100000 := by
    exact_mod_cast (show 182487 * (10:ℤ)^25 < Grid.target * 100000 from Grid.target_lower)
  unfold Grid.target at h
  push_cast at h
  unfold targetMass
  linarith only [h, target_pair 440 1271 (by decide) (by decide),
    target_pair 1559 2240 (by decide) (by decide),
    target_pair 2508 3189 (by decide) (by decide),
    target_pair 3476 4252 (by decide) (by decide)]

theorem unweighted (x : ℕ) (hx : x ≤ 9000) :
    |Tail.primitive (x/1000) - (Grid.endpoint x 0 : ℝ)/10^25| ≤ 1/(10:ℝ)^20 := by
  simpa only [Tail.primitive, pow_zero, one_mul] using real_endpoint x 0 hx (by decide)

theorem primitive_bounded (x : ℝ) : |Tail.primitive x| ≤ 2 := by
  have h : (Grid.endpoint 9000 0:ℝ)*10 < 13*(10:ℝ)^25 := by
    exact_mod_cast (show Grid.endpoint 9000 0*10 < 13*(10:ℤ)^25 from endpoint_nine)
  have h₉ := (abs_le.mp (unweighted 9000 (by decide))).2
  rw [show (↑(9000:ℕ):ℝ)/1000 = 9 by norm_num] at h₉
  have hm : Monotone Tail.primitive := monotone_of_deriv_nonneg
    (fun t => (deriv_primitive t).differentiableAt)
    (fun t => by rw [(deriv_primitive t).deriv]; exact (Real.exp_pos _).le)
  have ub (t : ℝ) : Tail.primitive t ≤ 2 := by
    linarith only [h, h₉, hm (min_le_right t 9), (abs_le.mp (Tail.clipped_upper t)).2]
  have hneg := ub (-x)
  rw [Tail.primitive_neg] at hneg
  exact abs_le.mpr ⟨by linarith, ub x⟩

theorem signed_endpoint (x : ℤ) :
    |Tail.primitive (x/1000) - (Grid.F x : ℝ)/10^25| ≤ 1/(10:ℝ)^15 := by
  have h := unweighted (min x.natAbs 9000) (min_le_right _ _)
  have he : (↑(min x.natAbs 9000):ℝ)/1000 = min |(x:ℝ)/1000| 9 := by
    rw [Nat.cast_min, Int.cast_natAbs, Int.cast_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<1000)]
    rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
    norm_num
  rw [he] at h
  have ht := Tail.primitive_clip ((x:ℝ)/1000)
  simp only [div_lt_iff₀ (by norm_num : (0:ℝ)<1000), zero_mul, Int.cast_lt_zero] at ht
  unfold Grid.F
  dsimp only
  by_cases hx : x < 0
  · rw [if_pos hx, mul_neg_one] at ht
    rw [if_pos hx, Int.cast_neg, abs_le]
    constructor <;> linarith only [abs_le.mp h, abs_le.mp ht]
  · rw [if_neg hx, mul_one] at ht
    rw [if_neg hx, abs_le]
    constructor <;> linarith only [abs_le.mp h, abs_le.mp ht]

theorem band_upper (t a b : ℤ) :
    Shape.band Tail.primitive (a/1000) (b/1000) (t/1000) ≤
    (Grid.shiftedBand t a b:ℝ)/10^25 + 1/10^13 := by
  have e₁ := (abs_le.mp (signed_endpoint (2*(b-t)))).2
  have e₂ := (abs_le.mp (signed_endpoint (2*(a-t)))).1
  have e₃ := (abs_le.mp (signed_endpoint (2*(b+t)))).2
  have e₄ := (abs_le.mp (signed_endpoint (2*(a+t)))).1
  unfold Shape.band Shape.seg Grid.shiftedBand
  push_cast at e₁ e₂ e₃ e₄ ⊢
  rw [show 2*(-((a:ℝ)/1000)-t/1000) = -(2*(a+(t:ℝ))/1000) by ring,
      show 2*(-((b:ℝ)/1000)-t/1000) = -(2*(b+(t:ℝ))/1000) by ring,
      Tail.primitive_neg, Tail.primitive_neg,
      show 2*((b:ℝ)/1000-t/1000) = 2*(b-(t:ℝ))/1000 by ring,
      show 2*((a:ℝ)/1000-t/1000) = 2*(a-(t:ℝ))/1000 by ring]
  linarith only [e₁,e₂,e₃,e₄]

theorem grid_upper (i : ℕ) (hi : i ≤ 426) :
    shiftedMass ((i:ℝ)/100) ≤ 1.791921 := by
  let t : ℤ := Int.ofNat (10*i)
  have ht : (t:ℝ)/1000 = (i:ℝ)/100 := by dsimp [t]; push_cast; ring
  have h : (Grid.shifted i:ℝ)*100000 < 179192*(10:ℝ)^25 := by
    exact_mod_cast (show Grid.shifted i*100000 < 179192*(10:ℤ)^25 from Grid.all_grid_points i hi)
  have h₁ := band_upper t 440 1271
  have h₂ := band_upper t 1559 2240
  have h₃ := band_upper t 2508 3189
  have h₄ := band_upper t 3476 4252
  rw [Grid.shifted] at h
  rw [show Int.ofNat (10*i) = t from rfl] at h
  push_cast at h
  rw [ht] at h₁ h₂ h₃ h₄
  norm_num at h₁ h₂ h₃ h₄
  unfold shiftedMass Shape.bands
  norm_num
  linarith only [h,h₁,h₂,h₃,h₄]

theorem shifted_uniform (t : ℝ) : shiftedMass t ≤ 1.792121 := by
  obtain ⟨_,_,d,d',b⟩ := Shape.bands_curvature Tail.primitive deriv_primitive primitive_bounded
  exact Gap.uniform d d' b (Shape.bands_clip Tail.primitive deriv_primitive
    Tail.primitive_neg) grid_upper t

/-- There are no support, discreteness, or regularity hypotheses on the mixing law. -/
theorem eight_interval_gap (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    0.01302 < (targetMass - ∫ t, shiftedMass t ∂ν) / Real.sqrt (2*Real.pi) := by
  apply Gap.mixture_gap target_lower shifted_uniform
  have hm : Monotone Tail.primitive := monotone_of_deriv_nonneg
    (fun t => (deriv_primitive t).differentiableAt)
    (fun t => by rw [(deriv_primitive t).deriv]; exact (Real.exp_pos _).le)
  have hc : Continuous shiftedMass := continuous_iff_continuousAt.mpr
    (fun t => (Shape.bands_deriv (f' := Shape.density) deriv_primitive t).continuousAt)
  apply (integrable_const (1.792121 : ℝ)).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ shiftedMass t from Shape.bands_nonneg hm t)]
    exact shifted_uniform t)

end
end GP.Witness
