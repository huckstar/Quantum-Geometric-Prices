import GeometricPriceLean.IQPIdeal
import GeometricPriceLean.IQPOrthoLaw
import GeometricPriceLean.IQPDesmooth

/-!
# Lower bounds for a bounded test of the ideal sampling law

First truncate the factor z² in the score. Applying the comparison
theorem to the complement of this bounded score gives the needed direction
of the inequality. Only the Gaussian expectation requires a tail limit.
-/

noncomputable section
namespace GP.Ideal
open GP.Adaptive GP.Cubic GP.Paths GP.Single GP.Comparison
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

private theorem layers {α : Type} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : α → ℝ} {B e : ℝ} (hB : 0 ≤ B)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ B) (hg' : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (h : ∀ t, μ.real {x | t ≤ f x} ≤ ν.real {x | t ≤ g x} + e) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂ν) + B*e := by
  have hi (ρ : Measure α) [IsProbabilityMeasure ρ] (F : α → ℝ) :
      IntegrableOn (fun t => ρ.real {x | t ≤ F x}) (Ioc (0:ℝ) B) := by
    have ha : Antitone (fun t => ρ.real {x | t ≤ F x}) :=
      fun _ _ htt => measureReal_mono (fun _ hx => htt.trans hx)
    exact ((ha.antitoneOn (Icc 0 B)).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have he : IntegrableOn (fun _ => e) (Ioc (0:ℝ) B) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  rw [hf.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (hf' x).1)
        (ae_of_all _ fun x => (hf' x).2),
      hg.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (hg' x).1)
        (ae_of_all _ fun x => (hg' x).2)]
  have heq : (∫ _ in Ioc (0:ℝ) B, e) = B * e := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hB]
  rw [← heq, ← integral_add (hi ν g) he]
  exact setIntegral_mono_on (hi μ f) ((hi ν g).add he) measurableSet_Ioc (fun t _ => h t)

variable {g : ℝ → ℝ} {L R : ℝ}

private def cutTest (g : ℝ → ℝ) (R x : ℝ) := g x * (min |x| R)^2

private theorem cut_range (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hr : 0 ≤ R) (x : ℝ) :
    0 ≤ cutTest g R x ∧ cutTest g R x ≤ R^2 ∧ cutTest g R x ≤ g x * x^2 := by
  have ht : 0 ≤ min |x| R := le_min (abs_nonneg _) hr
  refine ⟨mul_nonneg (hg x).1 (sq_nonneg _), ?_, ?_⟩
  · exact (mul_le_of_le_one_left (sq_nonneg _) (hg x).2).trans
      (pow_le_pow_left₀ ht (min_le_right _ _) 2)
  · exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ht
      (min_le_left _ _) 2).trans_eq (sq_abs _)) (hg x).1

private theorem cut_lip (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hr : 0 ≤ R)
    (hf : ∀ x y, |g x - g y| ≤ L * |x-y|) (x y : ℝ) :
    |cutTest g R x - cutTest g R y| ≤ (L * R^2 + 2*R) * |x-y| := by
  let c (z : ℝ) := min |z| R
  have cp (z : ℝ) : 0 ≤ c z := le_min (abs_nonneg _) hr
  have cr (z : ℝ) : c z ≤ R := min_le_right _ _
  have hxy : |c x - c y| ≤ |x-y| := by
    refine le_trans ?_ (abs_abs_sub_abs_le_abs_sub x y)
    have hmin (a b : ℝ) : min a R - min b R ≤ |a - b| := by
      rcases le_total b R with hb | hb
      · rw [min_eq_left hb]
        exact (sub_le_sub (min_le_left a R) (le_refl b)).trans (le_abs_self _)
      · rw [min_eq_right hb]
        exact (sub_nonpos.mpr (min_le_right _ _)).trans (abs_nonneg _)
    refine abs_le.mpr ⟨?_, hmin _ _⟩
    have hn := hmin |y| |x|
    rw [abs_sub_comm] at hn
    unfold c
    linarith
  rw [show cutTest g R x - cutTest g R y =
      (g x - g y) * (c x)^2 + g y * ((c x - c y) * (c x + c y)) by
        unfold cutTest c; ring, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_pow, sq_abs, mul_right_comm L]
    exact mul_le_mul (hf x y) (pow_le_pow_left₀ (cp x) (cr x) 2)
      (sq_nonneg _) ((abs_nonneg _).trans (hf _ _))
  · rw [abs_mul, abs_of_nonneg (hg y).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hg y).2).trans ?_
    rw [abs_mul, abs_of_nonneg (add_nonneg (cp x) (cp y)), mul_comm (2*R)]
    exact mul_le_mul hxy (by linarith [cr x, cr y]) (add_nonneg (cp x) (cp y)) (abs_nonneg _)

private theorem cut_limit (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hc : Continuous g) :
    Tendsto (fun n : ℕ => ∫ x, cutTest g n x ∂gaussianReal 0 1)
      atTop (nhds (∫ x, g x * x^2 ∂gaussianReal 0 1)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => x^2)
    (fun n => (show Continuous (cutTest g n) by unfold cutTest; fun_prop).aestronglyMeasurable)
    (GP.Gaussian.integrable_pow 1 2) ?_ ?_
  · intro n
    apply ae_of_all
    intro x
    have h := cut_range hg (Nat.cast_nonneg (α := ℝ) n) x
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2.2.trans (mul_le_of_le_one_left (sq_nonneg _) (hg x).2)
  · apply ae_of_all
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
    rw [cutTest, min_eq_left hn, sq_abs]

private theorem bounded_int {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {F : α → ℝ} {B : ℝ} (hf : Measurable F)
    (h : ∀ z, 0 ≤ F z ∧ F z ≤ B) : Integrable F μ := by
  refine (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h z).1]
  exact (h z).2

private theorem lower_from_complement {α : Type} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} {B d e : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hf : Measurable f) (hr : ∀ z, 0 ≤ f z ∧ f z ≤ B)
    (h : ∀ η, μ.real {z | η + d ≤ |B - f z|} ≤ ν.real {z | η ≤ |B - f z|} + e) :
    (∫ x, f x ∂ν) - (d + (B+d)*e) ≤ ∫ x, f x ∂μ := by
  have hb (x : α) : 0 ≤ B - f x := sub_nonneg.mpr (hr x).2
  have hu (x : α) : B - f x ≤ B := sub_le_self B (hr x).1
  have h₁ := (integrable_const B).sub (bounded_int μ hf hr)
  have h₂ := ((integrable_const B).sub (bounded_int ν hf hr)).add (integrable_const d)
  have hh : (∫ x, B - f x ∂μ) ≤ (∫ x, B - f x + d ∂ν) + (B + d)*e := by
    refine layers μ ν (add_nonneg hB hd) h₁ h₂
      (fun x => ⟨hb x, (hu x).trans (le_add_of_nonneg_right hd)⟩)
      (fun x => ⟨add_nonneg (hb x) hd, add_le_add (hu x) le_rfl⟩) ?_
    intro t
    simpa only [sub_add_cancel, abs_of_nonneg (hb _), sub_le_iff_le_add] using h (t-d)
  rw [integral_add (show Integrable (fun x => B - f x) ν from (integrable_const B).sub (bounded_int ν hf hr)) (integrable_const d),
    integral_sub (integrable_const B) (bounded_int μ hf hr),
    integral_sub (integrable_const B) (bounded_int ν hf hr)] at hh
  simp only [integral_const, measureReal_univ_eq_one, one_smul] at hh
  linarith only [hh]

private theorem one_label {m : ℕ} (a : Site m → Bit) (y : Site m)
    (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m)
    {f : ℝ → ℝ} {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hc : Continuous f) (hr : ∀ x, 0 ≤ f x ∧ f x ≤ B)
    (hf : ∀ x y, |f x - f y| ≤ K * |x-y|) :
    (∫ z, f z ∂gaussianReal 0 1) -
      (4*K/Real.sqrt u + (B + 4*K/Real.sqrt u)*Real.exp (-u)) ≤
        𝔼 X, f (amp a X y) := by
  let b := Pair.weights a 0 y
  let F (z : Fin 2 → ℝ) := f (z 0)
  have hF : Continuous F := by unfold F; fun_prop
  have hstep (x z : Fin 2 → ℝ) : |(B - F x) - (B - F z)| ≤ K * ‖x-z‖ := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-z) 0
  have hd : (Fintype.card (Fin 2):ℝ) ≤ u := by simp; linarith
  have h := lower_from_complement (PhaseLaw.law b) (Reference.law b) hB
    (by positivity : 0 ≤ 4*K/Real.sqrt u) hF.measurable (fun z => hr (z 0))
    (desmooth u hu hm hd b (Pair.weights_norm a 0 y) (Pair.weights_bound a 0 y u)
      (fun z => B - F z) (measurable_const.sub hF.measurable) K hK hstep)
  rw [PhaseLaw.integral _ _ hF.measurable] at h
  rw [← Reference.marginal b 0 (Pair.weights_norm a 0 y 0),
    integral_map (measurable_pi_apply 0).aemeasurable hc.aestronglyMeasurable]
  exact h

private theorem cost_zero (B K : ℝ) :
    Tendsto (fun m => 4*K/Real.sqrt (size m) +
      (B + 4*K/Real.sqrt (size m))*Real.exp (-(size m))) atTop (nhds 0) := by
  have hs : Tendsto (fun m => Real.sqrt (size m)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp size_grows
  have h : Tendsto (fun m => 4*K/Real.sqrt (size m)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hs
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp size_grows)
  simpa only [Function.comp_def, mul_zero, add_zero] using h.add ((h.const_add B).mul he)

/-- Uniform lower convergence for the score-weighted test. The cutoff
and the dimension threshold are independent of all public signs and
output labels. -/
theorem test_convergence (hL : 0 < L) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf : ∀ x y, |g x - g y| ≤ L * |x-y|) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ a : Site m → Bit,
      (∫ z, g z*z^2 ∂gaussianReal 0 1) - ε ≤
        (𝔼 X, ∑ y, g (Single.amp a X y) * Single.law a X y) := by
  have hl : LipschitzWith ⟨L,hL.le⟩ g := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using hf
  have hc := hl.continuous
  obtain ⟨n,hn⟩ := ((cut_limit hg hc).eventually_const_lt
    (sub_lt_self _ (half_pos he))).exists
  let R : ℝ := n
  let K := L * R^2 + 2*R
  have hr : 0 ≤ R := Nat.cast_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  have hF : Continuous (cutTest g R) := by unfold cutTest; fun_prop
  filter_upwards [size_grows.eventually (eventually_ge_atTop 64),
    (cost_zero (R^2) K).eventually_lt_const (half_pos he)] with m hu he'
  intro a
  have hm : size m ^ 100 = m := by rw [size_power]; norm_num
  have hswap :
      (𝔼 X, ∑ y, g (amp a X y) * Single.law a X y) =
      𝔼 y, 𝔼 X, g (amp a X y) * amp a X y ^ 2 := by
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro X _
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Single.law, mul_div_assoc]
  rw [hswap]
  apply Finset.le_expect Finset.univ_nonempty
  intro y _
  have h := one_label a y (size m) hu hm hK (sq_nonneg R) hF
    (fun x => ⟨(cut_range hg hr x).1, (cut_range hg hr x).2.1⟩) (cut_lip hg hr hf)
  refine le_trans ?_ (h.trans (Finset.expect_le_expect fun X _ =>
    (cut_range hg hr (amp a X y)).2.2))
  change (∫ z, g z*z^2 ∂gaussianReal 0 1) - ε/2 <
    ∫ z, cutTest g R z ∂gaussianReal 0 1 at hn
  linarith only [he', hn]

end GP.Ideal
