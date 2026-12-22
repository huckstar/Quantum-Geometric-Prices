import GeometricPriceLean.IQPCorrelation
import GeometricPriceLean.IQPRowBound
import GeometricPriceLean.IQPAvgCF
import GeometricPriceLean.IQPOffDiagonalRate
import GeometricPriceLean.IQPUniformBand
import GeometricPriceLean.IQPOneLayer

/-! Simultaneous control of a pair of translated outputs for polynomial
depth. The overlap error is the only term that grows with depth. -/
noncomputable section
namespace GP.Multi
open GP.Cubic GP.Characteristic GP.Smoothing GP.Comparison MeasureTheory ProbabilityTheory
open Real Finset Filter
open scoped BigOperators

theorem normal_exp (x : ℝ) : normalCF x = (Real.exp (-x/2) : ℂ) := by
  simp [normalCF]

theorem exp_one_side {x y : ℝ} (hx : x ≤ 0) :
    exp x - exp y ≤ |x-y| := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add, add_sub_cancel] at h
  have h' := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (exp_pos x).le
  have h'' := mul_le_of_le_one_left (abs_nonneg (x-y)) (exp_le_one_iff.mpr hx)
  linarith only [h,h',h'']

theorem normal_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖normalCF x - normalCF y‖ ≤ |x-y| / 2 := by
  rw [normal_exp, normal_exp, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h := exp_one_side (y := -y / 2) (show -x / 2 ≤ 0 by linarith)
  have g := exp_one_side (y := -x / 2) (show -y / 2 ≤ 0 by linarith)
  rw [abs_sub_comm, show -y/2 - -x/2 = (x-y)/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [show -y/2 - -x/2 = (x-y)/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at g
  exact abs_sub_le_iff.mpr ⟨h,g⟩

theorem var_pos (ω : Fin 2 → ℝ) {r : ℝ} (hr : |r| ≤ 1) : 0 ≤ variance ω r := by
  have h := mul_le_of_le_one_right (abs_nonneg (2*ω 0*ω 1)) hr
  rw [← abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have hh : |2*ω 0*ω 1*r| ≤ 2 * |ω 0| * |ω 1| := by
    rw [abs_mul,abs_mul, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact h
  have g := sq_nonneg (|ω 0| - |ω 1|)
  rw [sub_sq,sq_abs,sq_abs] at g
  unfold variance
  linarith only [g, (abs_le.mp hh).1]

theorem change_r {A : ℝ} (ω : Fin 2 → ℝ) (hw : ∀ i, |ω i| ≤ A)
    {r s : ℝ} (hr : |r| ≤ 1) (hs : |s| ≤ 1) :
    ‖normalCF (variance ω r) - normalCF (variance ω s)‖ ≤ A^2 * |r-s| := by
  refine (normal_lip (var_pos _ hr) (var_pos _ hs)).trans ?_
  rw [variance, variance, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ha := (abs_nonneg _).trans (hw 0)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul (hw 0) (hw 1) (abs_nonneg _) ha) (abs_nonneg (r-s))
  linarith only [h]

variable {m n : ℕ}

theorem index (hn : 0 < n) : ∃ (j : Fin n) (is : List (Fin n)),
    (List.finRange n).reverse = j::is ∧ j ∉ is ∧ is.Nodup := by
  have hd : (List.finRange n).reverse.Nodup := by simp; exact List.nodup_finRange n
  cases e : (List.finRange n).reverse with
  | nil =>
    have ht := congrArg List.length e
    simp at ht
    omega
  | cons j is =>
    rw [e, List.nodup_cons] at hd
    exact ⟨j,is,rfl,hd⟩

theorem comparison (a : Public m n) (b : Input m n) (y : Site m)
    (hn : 0 < n) (hs : 16 ≤ Single.root m)
    (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = (m:ℝ))
    (A : ℝ) (hA : A ≤ u) (ω : Fin 2 → ℝ) (hw : ∀ i, |ω i| ≤ A) :
    ‖transform (law a b y) ω - normalCF (variance ω (rho b))‖ ≤
      exp (-(u^20)) + A^2 * ((n:ℝ) * OffDiagonal.error m) := by
  obtain ⟨j,is,hf,hj,hi⟩ := index hn
  let B (X : Input m n) := GP.Box.combine (rows a b y is j X) ω
  have hw' (i : Fin 2) : |ω i| ≤ u := (hw i).trans hA
  have hv (X : Input m n) : ∑ x, B X x ^ 2 ≤ u^12 := by
    refine GP.Box.variance_bound (rows_norm a b y is j X) (by linarith) ?_ ?_
    · rw [Fintype.card_fin, Nat.cast_ofNat]; linarith
    · exact fun i => (hw' i).trans (le_self_pow₀ (by linarith) (by decide))
  have h1 := AvgCF.compare B u hu hm hv (combine_bound a b y is j hi u hu hm ω hw')
  have h2 := full_corr a b (fun l hl x => fourth a l hl x hs) is j hf
  rw [transform_eq a b y is j hj hf,
    ← Fintype.expect_const (ι := Input m n) (normalCF (variance ω (rho b))),
    ← Finset.expect_sub_distrib]
  refine (RCLike.norm_expect_le (K := ℂ)).trans ?_
  refine le_trans ?_ (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg A)))
  rw [Finset.mul_expect, ← Finset.expect_add_distrib]
  apply expect_le_expect
  intro X _
  have hd := dist_triangle (phaseCF (B X)) (normalCF (∑ x, B X x ^ 2)) (normalCF (variance ω (rho b)))
  simp only [dist_eq_norm] at hd
  refine hd.trans (add_le_add le_rfl ?_)
  unfold B
  rw [variance_eq]
  exact change_r ω hw (corr_abs _ _ _ _ _) (rho_abs b)

theorem cf_rate (C A : ℝ) :
    Tendsto (fun m : ℕ => exp (-(size m ^ 20)) + A^2 * ((m:ℝ)^C * OffDiagonal.error m))
      atTop (nhds 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by decide : 20 ≠ 0)).comp size_grows))
  simpa only [Function.comp_def, mul_zero, add_zero] using
    h.add ((OffDiagonal.error_rate C).const_mul (A^2))

theorem pair_limits (C ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (m:ℝ)^C →
      ∀ (a : Public m n) (b : Input m n) (y : Site m),
      Pair.centered (law a b y) Independent.p ≤ Independent.p*(1-Independent.p)*rho b^2 + ε ∧
      (law a b y).real (Pair.band {0}) - (∫ x, Ideal.clip x ∂Ideal.first (law a b y)) ≤
        Independent.p - OneLayer.τ + ε ∧
      |(∫ x, Ideal.clip x ∂Ideal.first (law a b y)) - OneLayer.τ| ≤ ε := by
  obtain ⟨A,hA,h⟩ := UniformBand.uniform_all ε he
  filter_upwards [size_grows.eventually (eventually_ge_atTop 64),
    size_grows.eventually (eventually_ge_atTop A),
    Single.root_grows.eventually (eventually_ge_atTop 16),
    (cf_rate C A).eventually (gt_mem_nhds (show 0 < 1/A by positivity))]
    with m hu ha hs hr
  intro n hn hg a b y
  apply h _ _ (rho_abs b)
  intro ω h0 h1
  have hw (i : Fin 2) : |ω i| ≤ A := by fin_cases i <;> assumption
  have hm : size m^100 = (m:ℝ) := by rw [size_power]; norm_num
  refine (comparison a b y hn hs _ hu hm A ha ω hw).trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _)) (sq_nonneg A))).trans (le_of_lt hr)

end GP.Multi
