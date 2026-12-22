import GeometricPriceLean.IQPMultiLaw
import GeometricPriceLean.IQPAvgCF
import GeometricPriceLean.IQPMultiMoment

/-! Controlling the moments of the two-row projection at the final
fresh layer. No independence between the shifted rows is needed. -/
noncomputable section
namespace GP.Multi
open GP.Cubic GP.Moments GP.Paths GP.Adaptive Real Finset
open scoped BigOperators

variable {m n : ℕ}

theorem frequency_budget (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = (m:ℝ)) :
    4*u ≤ (2:ℝ)^(Single.root m/2) := by
  have hp : 0 < u := by linarith only [hu]
  have hs : 64*u ≤ Single.root m := by
    rw [AvgCF.root_eq u hu hm]
    have hh : u^2 ≤ u^25 :=
      pow_le_pow_right₀ (show 1 ≤ u by linarith only [hu]) (by decide : 2 ≤ (25:ℕ))
    exact (mul_le_mul_of_nonneg_right hu hp.le).trans (by simpa only [sq] using hh)
  rw [Real.rpow_def_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hs0 : 0 ≤ Single.root m := by linarith only [hs,hp]
  linarith only [hs,hp,mul_le_mul_of_nonneg_right log_two_range.1 hs0]

private theorem power_split (a b : ℝ) (t : ℕ) :
    |a+b|^t ≤ 2^t * (|a|^t+|b|^t) := by
  rcases le_total |a| |b| with h | h
  · have he : |a+b| ≤ 2*|b| := (abs_add_le _ _).trans (by linarith only [h])
    refine (pow_le_pow_left₀ (abs_nonneg _) he t).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have he : |a+b| ≤ 2*|a| := (abs_add_le _ _).trans (by linarith only [h])
    refine (pow_le_pow_left₀ (abs_nonneg _) he t).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem combined_moment {Ω : Type} [Fintype Ω] (f g : Ω → ℝ)
    (t : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hf : (𝔼 x, |f x|^t) ≤ B^t) (hg : (𝔼 x, |g x|^t) ≤ B^t) :
    (𝔼 x, |f x + g x|^t) ≤ (4*B)^t := by
  by_cases ht : t = 0
  · subst t
    simpa using (expect_le_expect (s := univ) (fun x _ =>
      (show |f x + g x|^0 ≤ |f x|^0 by simp))).trans hf
  refine (Finset.expect_le_expect (s := univ)
    (fun x _ => power_split (f x) (g x) t)).trans ?_
  rw [← Finset.mul_expect,expect_add_distrib]
  have h2 : (2:ℝ) ≤ 2^t := le_self_pow₀ (by norm_num) ht
  calc
    _ ≤ 2^t * (B^t+B^t) := mul_le_mul_of_nonneg_left (add_le_add hf hg) (by positivity)
    _ ≤ 2^t * (2^t * B^t) := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity))
        (by positivity)
    _ = (4*B)^t := by rw [← mul_pow, ← mul_pow]; ring


private theorem scaled_row (a : Public m n) (b : Input m n) (y : Site m)
    (is : List (Fin n)) (p : Site m → Bit) (ω u : ℝ) (hw : |ω| ≤ u)
    (t : ℕ) (x : Site m)
    (hp : (𝔼 X, |pref a is X x|^t) ≤ (2:ℝ)^((Single.root m / 2)*(t:ℝ))) :
    (𝔼 X, |ω * (Single.vec p y x * pref a is (X+b) x)| ^ t) ≤
      (u * flatBound m (Single.root m / 2))^t := by
  have hs : (𝔼 X, |pref a is (X+b) x|^t) = 𝔼 X, |pref a is X x|^t :=
    Fintype.expect_equiv (Equiv.addRight b) _ _ (fun _ => rfl)
  have hv : |Single.vec p y x| = 1 / √((2:ℝ)^m) := by
    rw [← Real.sqrt_sq_eq_abs,Single.vec_sq,site_card,Real.sqrt_div (by norm_num)]
    simp
  simp_rw [abs_mul,mul_pow, ← Finset.mul_expect,hv,hs]
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at hp
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw t)
    (mul_le_mul_of_nonneg_left hp (by positivity))
    (by positivity) (pow_nonneg ((abs_nonneg ω).trans hw) _)).trans_eq ?_
  rw [← mul_pow, ← mul_pow,flatBound, one_div, inv_mul_eq_div, mul_pow u]

private theorem combine_aux (a : Public m n) (b : Input m n) (y : Site m)
    (is : List (Fin n)) (j : Fin n) (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = (m:ℝ))
    (ω : Fin 2 → ℝ) (hw : ∀ i, |ω i| ≤ u) (t : ℕ) (x : Site m)
    (hp : (𝔼 X, |pref a is X x|^t) ≤ (2:ℝ)^((Single.root m / 2)*(t:ℝ))) :
    (𝔼 X, |GP.Box.combine (rows a b y is j X) ω x|^t) ≤
      (Moments.flatBound m (Single.root m))^t := by
  have hu0 : 0 < u := by linarith only [hu]
  have h1 := scaled_row a 0 y is (a j) _ u (hw 0) t x hp
  simp only [add_zero] at h1
  have h2 := scaled_row a b y is (Pair.shift (a j) (b j)) _ u (hw 1) t x hp
  have hpos : 0 ≤ u * flatBound m (Single.root m / 2) := by
    unfold flatBound
    positivity
  simp only [GP.Box.combine,Fin.sum_univ_two]
  refine (combined_moment _ _ t _ hpos h1 h2).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc,flatBound,flatBound, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right (frequency_budget u hu hm) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),add_halves]

/-- A single-site moment bound on the joint projection row, uniformly in
the public signs, tape shift, label, remaining distinct layers and frequency. -/
theorem combine_bound (a : Public m n) (b : Input m n) (y : Site m)
    (is : List (Fin n)) (j : Fin n) (h : is.Nodup)
    (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = (m:ℝ))
    (ω : Fin 2 → ℝ) (hw : ∀ i, |ω i| ≤ u) (t : ℕ) (ht : (t:ℝ) ≤ Single.root m / 2)
    (x : Site m) :
    (𝔼 X, |GP.Box.combine (rows a b y is j X) ω x|^t) ≤
      (Moments.flatBound m (Single.root m))^t := by
  have hs : 16 ≤ Single.root m := by
    rw [AvgCF.root_eq u hu hm]
    exact (show 16 ≤ u by linarith only [hu]).trans
      (le_self_pow₀ (by linarith only [hu]) (by decide : 25 ≠ (0:ℕ)))
  exact combine_aux a b y is j u hu hm ω hw t x (GP.Multi.moment a is h x t hs ht)

end GP.Multi
