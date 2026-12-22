import GeometricPriceLean.IQPAvgMoment
import GeometricPriceLean.IQPMulti

/-!
# Moment induction for arbitrary lists of fresh cubic layers

The scaled amplitudes have constant squared norm for every input tape.
After conditioning on the preceding layers, this fixes the Gaussian
comparison variance at one for every output. The averaged moment estimate
requires a coordinate moment bound, which is propagated by induction.
-/

noncomputable section
namespace GP.Multi
open GP.Cubic GP.Paths GP.Wick Finset Real
open scoped BigOperators
variable {m n : ℕ}

/-- The elementary Gaussian bound needed for propagating a coordinate
moment to the next layer. -/
theorem gaussian_even_bounds (s : ℝ) (q : ℕ) (hq : 2 * (q:ℝ) ≤ s) :
    1 ≤ gaussian 1 (2 * q) ∧ gaussian 1 (2 * q) ≤ s ^ q := by
  induction q with
  | zero => simp [gaussian]
  | succ q ih =>
    push_cast at hq
    obtain ⟨hl, hu⟩ := ih (by linarith)
    rw [Nat.mul_succ, gaussian, mul_one, pow_succ']
    push_cast
    have hc : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
    constructor
    · exact one_le_mul_of_one_le_of_one_le (by linarith) hl
    · exact mul_le_mul (by linarith) hu (by linarith) (by linarith)

theorem root_power_slack {s : ℝ} (hs : 16 ≤ s) : 3 * s ≤ (2:ℝ)^(s / 2) := by
  have hp : 0 < s := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) hp.ne', Real.log_rpow (by norm_num)]
  have ht := Real.log_le_sub_one_of_pos (show 0 < s / 16 by positivity)
  rw [Real.log_div hp.ne' (by norm_num), show (16:ℝ) = 2^4 by norm_num, Real.log_pow] at ht
  have h2 : (1:ℝ)/2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
  norm_num at ht
  linarith only [ht, h3, hs, mul_le_mul_of_nonneg_left h2 (show 0 ≤ s / 2 - 4 by linarith)]

theorem err_le_one (m : ℕ) : Single.err m ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
    (by norm_num))

theorem moment_slack {s : ℝ} (hs : 16 ≤ s) (t : ℕ) (ht : 0 < t) :
    2 + s ^ t ≤ (2:ℝ) ^ (s / 2 * (t:ℝ)) := by
  have hp : 1 ≤ s := by linarith
  have h3 : (3:ℝ) ≤ 3 ^ t := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num)
      (show 1 ≤ t from ht)
  rw [Real.rpow_mul_natCast (by norm_num)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (root_power_slack hs) t)
  rw [mul_pow]
  have hpos := one_le_pow₀ hp (n := t)
  linarith only [hpos, mul_le_mul_of_nonneg_right h3 (show 0 ≤ s ^ t by linarith)]

/-- One unit of slack in the moment estimate suffices at every positive even
order in the admissible range. -/
theorem even_slack {s : ℝ} (hs : 16 ≤ s) (t : ℕ) (ht : (t:ℝ) ≤ s)
    (ht0 : 0 < t) (he : Even t) :
    gaussian 1 t + Single.err m ≤ (2:ℝ) ^ (s / 2 * (t:ℝ)) := by
  refine le_trans ?_ (moment_slack hs t ht0)
  obtain ⟨q, rfl⟩ := even_iff_two_dvd.mp he
  push_cast at ht
  have h1 : 1 ≤ s := by linarith
  have h2 := (gaussian_even_bounds s q ht).2
  have h3 := pow_le_pow_right₀ h1 (show q ≤ 2*q by omega)
  linarith only [err_le_one m, h2, h3]

/-- The random coefficient vector obtained by conditioning on the previous
layers. Each output has conditional variance exactly one. -/
def weight (a : Public m n) (is : List (Fin n)) (j : Fin n) (y : Site m)
    (X : Input m n) (x : Site m) : ℝ :=
  Single.vec (a j) y x * pref a is X x

theorem weight_norm (a : Public m n) (is : List (Fin n)) (j : Fin n) (y : Site m)
    (X : Input m n) : ∑ x, weight a is j y X x ^ 2 = 1 := by
  have hc : (0:ℝ) < Fintype.card (Site m) := by positivity
  simp only [weight, mul_pow, Single.vec_sq, ← Finset.mul_sum, pref_norm,
    one_div, inv_mul_cancel₀ hc.ne']

/-- Transfer a coordinate moment bound to the averaged flatness hypothesis. -/
theorem weight_moment (a : Public m n) (is : List (Fin n)) (j : Fin n) (y : Site m)
    (t : ℕ) (hs : 16 ≤ Single.root m)
    (hb : ∀ x, (𝔼 X, |pref a is X x| ^ t) ≤ (2:ℝ) ^ (Single.root m / 2 * (t:ℝ)))
    (x : Site m) :
    (𝔼 X, |weight a is j y X x| ^ t) ≤ (Moments.flatBound m (Single.root m)) ^ t := by
  have he : |Single.vec (a j) y x| = 1 / √((2:ℝ)^m) := by
    rw [← Real.sqrt_sq_eq_abs, Single.vec_sq, site_card, Real.sqrt_div (by norm_num)]
    simp
  simp only [weight, abs_mul, mul_pow, ← Finset.mul_expect, he]
  refine le_trans (mul_le_mul_of_nonneg_left (hb x) (by positivity)) ?_
  rw [Real.rpow_mul_natCast (by norm_num), ← mul_pow, one_div, inv_mul_eq_div]
  unfold Moments.flatBound
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (by linarith)) (Real.sqrt_nonneg _)

theorem abs_expect {Ω : Type} [Fintype Ω] (g : Ω → ℝ) :
    |𝔼 i, g i| ≤ 𝔼 i, |g i| := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

/-- Conditional application of the averaged moment estimate. In particular
the error is uniform in the number of layers and does not accumulate. -/
theorem fresh_moment (a : Public m n) (is : List (Fin n)) (j : Fin n) (hj : j ∉ is)
    (y : Site m) (t : ℕ) (hs : 16 ≤ Single.root m) (ht : (t:ℝ) ≤ Single.root m)
    (hb : ∀ x, (𝔼 X, |pref a is X x| ^ t) ≤ (2:ℝ) ^ (Single.root m / 2 * (t:ℝ))) :
    |(𝔼 X, pref a (j :: is) X y ^ t) - gaussian 1 t| ≤ Single.err m := by
  have h := GP.AvgMoment.bound (weight a is j y) hs (Single.root_pow m) t ht
    (weight_moment a is j y t hs hb)
  simp_rw [weight_norm] at h
  have hf : (𝔼 X, pref a (j :: is) X y ^ t) =
      𝔼 X, Moments.moment (weight a is j y X) t := by
    have e := fresh a is j hj (fun v => v y ^ t)
    simpa only [Fintype.expect_eq_sum_div_card, Moments.moment, weight] using e
  rw [hf]
  have h' := abs_expect (fun X => Moments.moment (weight a is j y X) t - gaussian 1 t)
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at h'
  exact h'.trans h

/-- Every even moment on the full range, including the empty circuit. -/
theorem even_all (a : Public m n) (is : List (Fin n)) (h : is.Nodup) (y : Site m)
    (t : ℕ) (hs : 16 ≤ Single.root m) (ht : (t:ℝ) ≤ Single.root m) (he : Even t) :
    (𝔼 X, |pref a is X y| ^ t) ≤ gaussian 1 t + Single.err m := by
  induction is generalizing y with
  | nil =>
    obtain ⟨q, rfl⟩ := even_iff_two_dvd.mp he
    push_cast at ht
    have hg := (gaussian_even_bounds (Single.root m) q ht).1
    have herr : 0 < Single.err m := Real.exp_pos _
    simp only [pref, layers, List.map_nil, run, abs_one, one_pow, Fintype.expect_const]
    exact hg.trans (le_add_of_nonneg_right herr.le)
  | cons j is ih =>
    obtain ⟨hj, hi⟩ := List.nodup_cons.mp h
    have hb (x : Site m) :
        (𝔼 X, |pref a is X x| ^ t) ≤ (2:ℝ) ^ (Single.root m / 2 * (t:ℝ)) := by
      rcases Nat.eq_zero_or_pos t with hzero | hpos
      · simp [hzero]
      · exact (ih hi x).trans (even_slack hs t ht hpos he)
    have hh := (abs_le.mp (fresh_moment a is j hj y t hs ht hb)).2
    simp_rw [he.pow_abs]
    linarith only [hh]

/-- Even moments of the nonempty circuit agree with the normal moments
to the single-layer tolerance, in both directions. -/
theorem even_error (a : Public m n) (is : List (Fin n)) (h : is.Nodup) (hne : is ≠ [])
    (y : Site m) (t : ℕ) (hs : 16 ≤ Single.root m) (ht : (t:ℝ) ≤ Single.root m) (he : Even t) :
    |(𝔼 X, |pref a is X y| ^ t) - gaussian 1 t| ≤ Single.err m := by
  cases is with
  | nil => exact (hne rfl).elim
  | cons j is =>
    obtain ⟨hj, hi⟩ := List.nodup_cons.mp h
    simp_rw [he.pow_abs]
    apply fresh_moment a is j hj y t hs ht
    intro x
    rcases Nat.eq_zero_or_pos t with hzero | hpos
    · simp [hzero]
    · exact (even_all a is hi x t hs ht he).trans (even_slack hs t ht hpos he)

theorem even_moment (a : Public m n) (is : List (Fin n)) (h : is.Nodup) (hne : is ≠ [])
    (y : Site m) (t : ℕ) (hs : 16 ≤ Single.root m) (ht : (t:ℝ) ≤ Single.root m) (he : Even t) :
    (𝔼 X, |pref a is X y| ^ t) ≤ gaussian 1 t + Single.err m := by
  linarith only [(abs_le.mp (even_error a is h hne y t hs ht he)).2]

theorem fourth (a : Public m n) (is : List (Fin n)) (h : is.Nodup)
    (y : Site m) (hs : 16 ≤ Single.root m) :
    (𝔼 X, |pref a is X y| ^ 4) ≤ 4 := by
  have ht : ((4:ℕ):ℝ) ≤ Single.root m := by norm_num; linarith
  have hh := even_all a is h y 4 hs ht (by decide)
  have hg : gaussian 1 4 = 3 := by norm_num [gaussian]
  linarith only [hg, hh, err_le_one m]

/-- For an arbitrary order t in the lower half of the range, use the
available even moment of order 2t. This includes t = 0. -/
theorem moment (a : Public m n) (is : List (Fin n)) (h : is.Nodup)
    (y : Site m) (t : ℕ) (hs : 16 ≤ Single.root m) (ht : (t:ℝ) ≤ Single.root m / 2) :
    (𝔼 X, |pref a is X y| ^ t) ≤ (2:ℝ) ^ (Single.root m / 2 * (t:ℝ)) := by
  rcases Nat.eq_zero_or_pos t with hzero | hpos
  · simp [hzero]
  have ht' : 2 * (t:ℝ) ≤ Single.root m := by linarith
  have he := even_all a is h y (2*t) hs (by push_cast; exact ht') (even_two_mul t)
  have hg := (gaussian_even_bounds _ t ht').2
  have hpt (X : Input m n) : |pref a is X y| ^ t ≤ 1 + |pref a is X y| ^ (2 * t) := by
    rw [Nat.mul_comm, pow_mul]
    nlinarith only [sq_nonneg (|pref a is X y| ^ t - 1/2)]
  have hh := Finset.expect_le_expect (s := univ) (fun X _ => hpt X)
  rw [Finset.expect_add_distrib, Fintype.expect_const] at hh
  refine le_trans ?_ (moment_slack hs t hpos)
  linarith only [hh, he, hg, err_le_one m]

end GP.Multi
