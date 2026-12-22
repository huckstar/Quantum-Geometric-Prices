import GeometricPriceLean.IQPGaussian
import GeometricPriceLean.IQPMomentRate
import GeometricPriceLean.IQPFixed

/-! Specialization to the single-layer IQP circuit. The estimates are
uniform over all deterministic public sign patterns and output labels. -/
namespace GP.Single
open GP.Paths GP.Cubic GP.Adaptive GP.Moments GP.Wick
open Finset Real Filter
open scoped BigOperators
noncomputable section

variable {m : ℕ}
def root (m : ℕ) : ℝ := (m:ℝ) ^ ((1:ℝ)/4)
def err (m : ℕ) := exp (-(m:ℝ)/8)
theorem root_pow (m : ℕ) : root m ^ 4 = m := by
  rw [root, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem root_grows : Tendsto root atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop

theorem err_zero : Tendsto err atTop (nhds 0) := by
  have hh := (tendsto_div_const_atTop_of_pos (by norm_num : (0:ℝ) < 8)).mpr
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold err; simpa only [Function.comp_def,neg_div] using
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)

theorem fixed_moment (t : ℕ) (b : ∀ m, Site m → ℝ)
    (norm : ∀ᶠ m in atTop, ∑ x, b m x^2 = 1)
    (hb : ∀ᶠ m in atTop, ∀ x, |b m x| ≤ flatBound m (root m)) :
    Tendsto (fun m => moment (b m) t) atTop (nhds (gaussian 1 t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ err_zero
  filter_upwards [norm,hb,root_grows.eventually (eventually_ge_atTop 16),
    root_grows.eventually (eventually_ge_atTop (t:ℝ))] with m hn hd hs ht
  rw [Real.dist_eq, ← hn]
  exact uniform_moment_error _ hs (root_pow m) hd t ht

def vec (b : Site m → Bit) (y x : Site m) := walsh x y * paritySign (b x)

def amp (b : Site m → Bit) (X : Tape m) (y : Site m) := sumPhase (vec b y) X

def law (b : Site m → Bit) (X : Tape m) (y : Site m) :=
  (amp b X y)^2 / Fintype.card (Site m)

theorem one_layer (b : Site m → Bit) (X : Tape m) (y : Site m) :
    amp b X y = score (n:=1) (fun _ => b) (fun _ => X) y := by
  change _ = run (fun _ => 1) (fun _ : Fin 1 => X)
    (layers (fun _ : Fin 1 => b) [0]) y
  simp [amp, sumPhase, vec, layers, run, layer]

theorem normalized (b : Site m → Bit) (X : Tape m) :
    (∀ y, 0 ≤ law b X y) ∧ ∑ y, law b X y = 1 := by
  have he : law b X = prob (fun _ : Fin 1 => b) (fun _ => X) := by
    funext y
    rw [law, one_layer, prob]
  rw [he]
  exact prob_normalized _ _

theorem vec_sq (b : Site m → Bit) (y x : Site m) :
    vec b y x ^ 2 = 1 / (Fintype.card (Site m) : ℝ) := by
  rw [vec,walsh,mul_pow,div_pow,sign_sq,sign_sq,mul_one,Real.sq_sqrt (by positivity)]

theorem vec_norm (b : Site m → Bit) (y : Site m) : ∑ x, vec b y x^2 = 1 := by
  have hp : (0:ℝ) < Fintype.card (Site m) := by positivity
  simp [vec_sq, hp.ne']

theorem vec_bounded (b : Site m → Bit) (y x : Site m) :
    |vec b y x| ≤ flatBound m (root m) := by
  have he : |vec b y x| = 1 / √((2:ℝ)^m) := by
    rw [← Real.sqrt_sq_eq_abs, vec_sq, site_card, Real.sqrt_div (by norm_num)]
    simp
  rw [he, flatBound]
  exact div_le_div_of_nonneg_right (Real.one_le_rpow (by norm_num) (by unfold root; positivity))
    (by positivity)

theorem circuit_moment (b : Site m → Bit) (y : Site m) (t : ℕ)
    (hs : 16 ≤ root m) (ht : (t:ℝ) ≤ root m) :
    |(𝔼 X, (amp b X y)^t) - gaussian 1 t| ≤ err m := by
  have h := uniform_moment_error (vec b y) hs (root_pow m) (vec_bounded b y) t ht
  rw [vec_norm] at h
  rw [Fintype.expect_eq_sum_div_card]
  exact h

theorem fourth (b : Site m → Bit) (hs : 16 ≤ root m) :
    GP.Fixed.secondMoment (law b) ≤ 3 + err m := by
  have hc : (0:ℝ) < Fintype.card (Site m) := by positivity
  have he (X : Tape m) (y : Site m) : (GP.Fixed.score (law b) X y)^2 = (amp b X y)^4 := by
    rw [GP.Fixed.score,law, mul_div_cancel₀ _ hc.ne']
    ring
  rw [GP.Fixed.secondMoment,Finset.expect_comm]
  apply Finset.expect_le univ_nonempty
  intro y _
  simp_rw [he]
  have h := (abs_le.mp (circuit_moment b y 4 hs (by norm_num; linarith))).2
  have he' : gaussian 1 4 = 3 := by norm_num [gaussian]
  linarith


open MeasureTheory ProbabilityTheory
/-- The fixed-order assertion in Lemma 7 for arbitrary public phases. -/
theorem gaussian_convergence (t : ℕ) (b : ∀ m, Site m → Bit) (y : ∀ m, Site m) :
    Tendsto (fun m => 𝔼 X, (amp (b m) X (y m))^t) atTop
      (nhds (∫ z : ℝ, z^t ∂gaussianReal 0 1)) := by
  rw [GP.Gaussian.moment]
  simp only [NNReal.coe_one, Fintype.expect_eq_sum_div_card]
  exact fixed_moment t (fun m => vec (b m) (y m))
    (Eventually.of_forall fun _ => vec_norm _ _) (Eventually.of_forall fun _ => vec_bounded _ _)

/-- Simultaneous vectors can repeat. There is no covariance inversion. -/
theorem unit_convergence (t : ℕ) (b : ∀ m, Site m → ℝ)
    (norm : ∀ᶠ m in atTop, ∑ x, b m x^2 = 1)
    (hb : ∀ᶠ m in atTop, ∀ x, |b m x| ≤ (2:ℝ)^((m:ℝ)^((1:ℝ)/10)) / √((2:ℝ)^m)) :
    Tendsto (fun m => moment (b m) t) atTop (nhds (∫ z : ℝ, z^t ∂gaussianReal 0 1)) := by
  rw [GP.Gaussian.moment, NNReal.coe_one]
  apply fixed_moment t b norm
  filter_upwards [hb,eventually_ge_atTop 1] with m h hm
  intro x
  apply (h x).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact rpow_le_rpow_of_exponent_le (by norm_num) (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hm) (by norm_num : (1:ℝ)/10 ≤ 1/4))

end
end GP.Single
