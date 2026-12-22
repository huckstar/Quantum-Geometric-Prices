import GeometricPriceLean.IQPAdaptiveResult
import GeometricPriceLean.IQPTarget

/-! Lists of sunflowers and the conversion from the numerical witness law
to a test of the squared-amplitude weighted standard Gaussian. -/

noncomputable section
namespace GP.Flower
open GP.Cubic GP.Paths GP.Adaptive GP.FiberRows GP.ListRate GP.ListTest Filter Module Finset
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

theorem weighted (g : ℝ → ℝ) :
    (∫ z, g z * z^2 ∂gaussianReal 0 1) = ∫ z, g z ∂Target.law := by
  have hm : Measurable (fun x => ENNReal.ofReal (Target.weight x / Variation.Z)) := by
    unfold Target.weight
    fun_prop
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, Target.law,
    integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (Target.density_nonneg x), smul_eq_mul, smul_eq_mul,
    gaussianPDFReal, Target.weight, Variation.Z]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  ring

theorem B_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 2 ≤ k m ∧ B m ≤ δ := by
  filter_upwards [log_grows.eventually (eventually_ge_atTop (1/δ)),
    h_grows.eventually (eventually_ge_atTop 1)] with m hm hh
  constructor
  · have hk : 6 * h m ≤ (k m : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (2:ℝ) ≤ (k m:ℝ) by linarith)
  · have ht : 1 / δ ≤ Real.log (m:ℝ) * h m ^ 4 :=
      hm.trans (le_mul_of_one_le_right ((by positivity : (0:ℝ) ≤ 1/δ).trans hm) (one_le_pow₀ hh))
    exact (one_div_le_one_div_of_le (by positivity) ht).trans (by simp)

def budget (m : ℕ) := 6 * (k m)^3

theorem budget_bound : ∀ᶠ m : ℕ in atTop, (budget m : ℝ) ≤ 1600 * (h m)^3 := by
  filter_upwards [k_width, h_grows.eventually (eventually_ge_atTop 1)] with m hw hh
  push_cast at hw
  have hl : (k m:ℝ) ≤ (19/3) * h m := by linarith
  have hc := pow_le_pow_left₀ (by positivity) hl 3
  unfold budget
  push_cast
  linarith only [hc, show 0 ≤ h m ^ 3 by positivity]

variable {m : ℕ}

abbrev Family (m : ℕ) := {T : Finset (Triple m) // T.card = k m ∧
  ∃ R : Finset (Fin m), R.card ≤ 2 ∧ (∀ e ∈ T, R ⊆ e.val) ∧
    (T : Set (Triple m)).PairwiseDisjoint (fun e => e.val \ R)}

def V (T : Family m) := coordinate T.val

theorem count_families : (Fintype.card (Family m) : ℝ) ≤ (m:ℝ)^(3*k m) := by
  let e : Family m → {T : Finset (Triple m) // T.card = k m} :=
    fun t => ⟨t.val,t.property.1⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (Subtype.mk.inj he)
  have h := Fintype.card_le_of_injective e hi
  rw [Fintype.card_finset_len,triple_card] at h
  have hn : Fintype.card (Family m) ≤ m^(3*k m) :=
    h.trans ((Nat.choose_le_pow _ _).trans (by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.choose_le_pow m 3) _))
  exact_mod_cast hn

end GP.Flower
