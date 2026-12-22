import GeometricPriceLean.IQPIdeal

/-! Uniform guessing in the one-layer model.
The TV loss is exactly the mean clipped score deficit, on every tape.
All convergence estimates are uniform in the public signs. -/

noncomputable section
namespace GP.Guess
open GP.Adaptive GP.Paths GP.Cubic GP.Single GP.Ideal
open GP.Cells (tv)
open Filter MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

def uniform (m : ℕ) (_ : Site m) : ℝ := 1 / Fintype.card (Site m)

theorem uniform_sum (m : ℕ) : ∑ y, uniform m y = 1 := by
  have hp : (0:ℝ) < Fintype.card (Site m) := by positivity
  simp [uniform,hp.ne']

variable {m : ℕ} (p : Site m → Bit)

theorem tv_eq (X : Tape m) :
    tv (Single.law p X) (uniform m) = 𝔼 y, clip (amp p X y) := by
  have he (y : Site m) : |Single.law p X y - uniform m y| =
      Single.law p X y - uniform m y + 2 * (clip (amp p X y) / Fintype.card (Site m)) := by
    rw [Single.law,uniform, ← sub_div,abs_div,Nat.abs_cast, clip]
    rcases le_total (amp p X y ^ 2) 1 with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  simp_rw [tv, he, sum_add_distrib, sum_sub_distrib, (normalized p X).2,
    uniform_sum, ← Finset.mul_sum, ← Finset.sum_div, Fintype.expect_eq_sum_div_card]
  ring

theorem tv_mean :
    (𝔼 X, tv (Single.law p X) (uniform m)) =
      𝔼 y, ∫ x, clip x ∂first (Pair.law p 0 y) := by
  simp_rw [tv_eq, first_clip]
  exact Finset.expect_comm _ _ _

def error (u : ℝ) := 2 * Real.exp (-(u^6)) + 8 * Real.exp (-u/2) + 8 / Real.sqrt u

theorem band_estimate (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) (y : Site m) (r : ℝ) :
    |(first (Pair.law p 0 y)).real {x | |x| ≤ r} -
      (gaussianReal 0 1).real {x | |x| ≤ r}| ≤ error u := by
  have hd : (Fintype.card (Fin 2) : ℝ) ≤ u := by
    rw [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have he : first (Reference.law (Pair.weights p 0 y)) = gaussianReal 0 1 :=
    Reference.marginal _ 0 (Pair.weights_norm p 0 y 0)
  rw [← he, first_probability, first_probability, Pair.law_eq]
  have ht := Comparison.smoothed u hu hm hd (Pair.weights p 0 y)
    (Pair.weights_norm p 0 y) (Pair.weights_bound p 0 y u)
  unfold Comparison.smoothTV at ht
  refine (Bands.band_bound _ _ (fun i =>
    Reference.marginal _ i (Pair.weights_norm p 0 y i)) u hu {0} r).trans ?_
  norm_num only [Fintype.card_fin, Nat.cast_ofNat]
  unfold error
  linarith only [ht]

theorem clip_estimate (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) (y : Site m) :
    |(∫ x, clip x ∂first (Pair.law p 0 y)) - 2 * gaussianPDFReal 0 1 1| ≤ error u := by
  have h := band_estimate p u hu hm y
  have ha := clip_bound _ _ h
  have hb := clip_bound (gaussianReal 0 1) (first (Pair.law p 0 y)) (ε := error u)
    (fun r => by rw [abs_sub_comm]; exact h r)
  rw [gaussian_clip] at ha hb
  exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩

theorem estimate (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) :
    |(𝔼 X, tv (Single.law p X) (uniform m)) - 2 * gaussianPDFReal 0 1 1| ≤ error u := by
  rw [tv_mean, ← Fintype.expect_const (ι := Site m) (2 * gaussianPDFReal 0 1 1),
    ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty (fun y _ => clip_estimate p u hu hm y))

theorem ideal_estimate (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) :
    |Fixed.original (Single.law p) -
      ((gaussianReal 0 1).real (Set.Icc (-1) 1) - 2 * gaussianPDFReal 0 1 1)| ≤ 2 * error u := by
  have he : Set.Icc (-1:ℝ) 1 = {x : ℝ | |x| ≤ 1} := by ext x; exact abs_le.symm
  rw [he, original_eq, ← Fintype.expect_const (ι := Site m)
    ((gaussianReal 0 1).real _ - _), ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro y _
  rw [clipped_expectation]
  have h1 := abs_le.mp (clip_estimate p u hu hm y)
  have h2 := abs_le.mp (band_estimate p u hu hm y 1)
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2]

theorem error_zero : Tendsto error atTop (nhds 0) := by
  have he : Tendsto (fun u : ℝ => Real.exp (-u/2)) atTop (nhds 0) := by
    have hh := (tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_id
    simpa only [Function.comp_def, neg_div] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)
  have hf : Tendsto (fun u : ℝ => Real.exp (-(u^6))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (by norm_num : (6:ℕ) ≠ 0)))
  have hg : Tendsto Real.sqrt atTop atTop := by
    change Tendsto (fun x => Real.sqrt x) atTop atTop
    simp only [Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  simpa only [error,mul_zero,add_zero] using
    ((hf.const_mul 2).add (he.const_mul 8)).add ((tendsto_const_nhds (x := 8)).div_atTop hg)

theorem convergence (s : ∀ m, Site m → Bit) :
    Tendsto (fun m => 𝔼 X, tv (Single.law (s m) X) (uniform m)) atTop
      (nhds (2 * gaussianPDFReal 0 1 1)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (error_zero.comp Comparison.size_grows)
  filter_upwards [Comparison.size_grows.eventually (eventually_ge_atTop 64)] with m hm
  rw [Real.dist_eq]
  exact estimate (s m) _ hm (by rw [Comparison.size_power]; norm_num)

theorem ideal_convergence (s : ∀ m, Site m → Bit) :
    Tendsto (fun m => Fixed.original (Single.law (s m))) atTop
      (nhds ((gaussianReal 0 1).real (Set.Icc (-1) 1) - 2 * gaussianPDFReal 0 1 1)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have he := (error_zero.comp Comparison.size_grows).const_mul 2
  rw [mul_zero] at he
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
  filter_upwards [Comparison.size_grows.eventually (eventually_ge_atTop 64)] with m hm
  rw [Real.dist_eq]
  exact ideal_estimate (s m) _ hm (by rw [Comparison.size_power]; norm_num)


/-- Read the full input with probability ρ. On the remaining branch,
draw a uniform label independently of the input. -/
def mixture (ρ : ℝ) (X : Tape m) (y : Site m) :=
  ρ * Single.law p X y + (1-ρ) * uniform m y

theorem mixture_normalized {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (X : Tape m) :
    (∀ y, 0 ≤ mixture p ρ X y) ∧ ∑ y, mixture p ρ X y = 1 := by
  constructor
  · intro y
    exact add_nonneg (mul_nonneg h₀ ((normalized p X).1 y))
      (mul_nonneg (sub_nonneg.mpr h₁) (by unfold uniform; positivity))
  · simp_rw [mixture, sum_add_distrib, ← Finset.mul_sum, (normalized p X).2, uniform_sum]
    ring

theorem mixture_tv {ρ : ℝ} (h₁ : ρ ≤ 1) (X : Tape m) :
    tv (Single.law p X) (mixture p ρ X) =
      (1-ρ) * tv (Single.law p X) (uniform m) := by
  have he (y : Site m) : Single.law p X y - mixture p ρ X y =
      (1-ρ) * (Single.law p X y - uniform m y) := by unfold mixture; ring
  simp_rw [tv, he, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁),
    ← Finset.mul_sum, mul_div_assoc]

theorem mixture_convergence (s : ∀ m, Site m → Bit) {ρ : ℝ} (h₁ : ρ ≤ 1) :
    Tendsto (fun m => 𝔼 X, tv (Single.law (s m) X) (mixture (s m) ρ X)) atTop
      (nhds ((1-ρ) * (2 * gaussianPDFReal 0 1 1))) := by
  simp_rw [mixture_tv _ h₁, ← Finset.mul_expect]
  exact (convergence s).const_mul _

end GP.Guess

