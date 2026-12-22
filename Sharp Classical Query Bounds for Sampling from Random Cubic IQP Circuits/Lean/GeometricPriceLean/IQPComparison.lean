import GeometricPriceLean.IQPUniformCF
import GeometricPriceLean.IQPPhaseLaw
import GeometricPriceLean.IQPReference
import GeometricPriceLean.IQPSmoothedTV
import GeometricPriceLean.IQPProductRate
import Mathlib.Data.Real.Pi.Bounds

/-!
# Lemma 7. Simultaneous Gaussian comparison

Both laws are concrete pushforwards. The phase law uses a single uniform
coefficient tape, and the comparison law uses a single vector of independent
normal variables for all coordinates. Positive variances are specified as
variances, not standard deviations. Total variation after adding independent
Gaussian noise is one half the L¹ distance of the convolution densities.
-/
namespace GP.Comparison
open GP.Cubic GP.Moments GP.Smoothing Real Filter MeasureTheory
open scoped NNReal

noncomputable section
variable {m : ℕ} {ι : Type} [Fintype ι]

def noise (u : ℝ) : ℝ≥0 := ⟨1 / u^2, by positivity⟩

def smoothTV (b : ι → Site m → ℝ) (u : ℝ) :=
  (∫ a, |density (PhaseLaw.law b) (fun _ => noise u) a -
         density (Reference.law b) (fun _ => noise u) a|) / 2

theorem box_transform (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m)
    (hd : (Fintype.card ι:ℝ) ≤ u) (b : ι → Site m → ℝ)
    (hn : ∀ i, ∑ x, b i x ^ 2 = 1)
    (hb : ∀ i x, |b i x| ≤ flatBound m (u^10)) (ω : ι → ℝ)
    (hw : ∀ i, |ω i| ≤ u^5) :
    ‖transform (PhaseLaw.law b) ω - transform (Reference.law b) ω‖ ≤ exp (-(u^20)) := by
  rw [PhaseLaw.transform, Reference.transform_law]
  exact Box.uniform_cf u hu hm hd b hn hb ω hw

theorem peak_bound {u : ℝ} (hu : 64 ≤ u) :
    (√(2 * Real.pi * (noise u:ℝ)))⁻¹ ≤ u := by
  have hp : 0 < u := by linarith
  have hn : 0 < (noise u:ℝ) := show 0 < 1 / u^2 by positivity
  rw [inv_le_comm₀ (by positivity) hp]
  apply Real.le_sqrt_of_sq_le
  change u⁻¹^2 ≤ 2*Real.pi*(1 / u^2)
  rw [inv_pow,one_div]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

/-- Explicit finite-dimensional form with u = m^(1/100) and D ≤ u. -/
theorem smoothed (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m)
    (hd : (Fintype.card ι:ℝ) ≤ u) (b : ι → Site m → ℝ)
    (hn : ∀ i, ∑ x, b i x ^ 2 = 1)
    (hb : ∀ i x, |b i x| ≤ flatBound m (u^10)) :
    smoothTV b u ≤ exp (-(u^6)) := by
  have hpos : 0 < u := by linarith
  have hv : 0 < noise u := show (0:ℝ) < 1/u^2 by positivity
  have hv1 : noise u ≤ 1 := by
    change (1:ℝ)/u^2 ≤ 1
    exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  refine (common_smoothed_tv _ _ (noise u) hv hv1
    (show 0 ≤ u^20 by positivity) (show 0 ≤ u^5 by positivity)
    (exp_pos _).le (fun i => Reference.marginal b i (hn i))
    (box_transform u hu hm hd b hn hb)).trans ?_
  refine le_trans ?_ (TVRate.bound u hu _ hd)
  rw [show -(noise u : ℝ) * (u^5)^2 / 2 = -((u^5)^2)/(u^2)/2 by
    change -(1/u^2) * (u^5)^2 / 2 = _
    ring]
  rw [show 2*((Fintype.card ι:ℝ)*(2*exp (-((u^5)^2)/(u^2)/2))) =
      4*Fintype.card ι*exp (-((u^5)^2)/(u^2)/2) by ring,
      show (Fintype.card ι:ℝ)*(4*exp (-((u^20)^2)/8)) =
      4*Fintype.card ι*exp (-((u^20)^2)/8) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (peak_bound hu) _) (by positivity))
    (by positivity)) le_rfl

theorem translated (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m)
    (hd : (Fintype.card ι:ℝ) ≤ u) (b : ι → Site m → ℝ)
    (hn : ∀ i, ∑ x, b i x ^ 2 = 1)
    (hb : ∀ i x, |b i x| ≤ flatBound m (u^10))
    (v : ι → ℝ≥0) (hv : ∀ i, 1 / u ≤ (v i:ℝ)) (a : ι → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hupper : A ≤ exp (u^6)) :
    |A * bumps (PhaseLaw.law b) v a - A * bumps (Reference.law b) v a| ≤
      exp (-(u^6)) := by
  have hp : 0 < u := by linarith
  have hpos (i : ι) : 0 < v i := NNReal.coe_pos.mp <| lt_of_lt_of_le (show (0:ℝ)<1/u by positivity) (hv i)
  exact (product_test_bound _ _ v hpos (by positivity) (exp_pos _).le hA
    (box_transform u hu hm hd b hn hb) a).trans (TVRate.product_bound u hu hd v hv hA hupper)

def size (m : ℕ) := (m:ℝ)^((1:ℝ)/100)

theorem size_grows : Tendsto size atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp tendsto_natCast_atTop_atTop

theorem size_power (m k : ℕ) : size m ^ k = (m:ℝ) ^ ((k:ℝ) / 100) := by
  rw [size, ← rpow_mul_natCast (by positivity)]
  congr 1
  ring

/-- The error estimates hold simultaneously for all row matrices, centers
and admitted test parameters beyond a common threshold. Any subpolynomial
dimension is eventually within this dimension cap. -/
theorem simultaneous (C w : ℝ) (hw : 0 < w) :
    ∀ᶠ m : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ size m →
    ∀ b : Fin D → Site m → ℝ, (∀ i, ∑ x, b i x ^ 2 = 1) →
      (∀ i x, |b i x| ≤ (2:ℝ)^((m:ℝ)^((1:ℝ)/10)) / √((2:ℝ)^m)) →
      smoothTV b (size m) ≤ exp (-((m:ℝ)^((6:ℝ)/100))) ∧
      ∀ v : Fin D → ℝ≥0, (∀ i, w ≤ (v i:ℝ)) → ∀ (a : Fin D → ℝ) (A : ℝ),
        0 ≤ A → A ≤ exp ((Real.log m)^C) →
        |A * bumps (PhaseLaw.law b) v a - A * bumps (Reference.law b) v a| ≤
          exp (-((m:ℝ)^((6:ℝ)/100))) := by
  filter_upwards [size_grows.eventually (eventually_ge_atTop 64),
      size_grows.eventually (eventually_ge_atTop (1/w)), TVRate.log_power_budget C]
    with m hu hwidth hbudget
  intro D hd b hn hb
  have hcard : (Fintype.card (Fin D):ℝ) ≤ size m := by simpa using hd
  have hm : size m^100 = m := by rw [size_power]; norm_num
  have h10 : size m^10 = (m:ℝ)^((1:ℝ)/10) := by rw [size_power]; norm_num
  have h6 : size m^6 = (m:ℝ)^((6:ℝ)/100) := by rw [size_power]; norm_num
  have hmax (i : Fin D) (x : Site m) : |b i x| ≤ flatBound m (size m^10) := by
    rw [flatBound,h10]
    exact hb i x
  rw [← h6]
  refine ⟨smoothed _ hu hm hcard b hn hmax, ?_⟩
  intro v hv a A hA hupper
  have h0 : 0 < size m := by linarith
  have hmin : 1 / size m ≤ w := (div_le_iff₀ h0).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hw).mp hwidth)
  exact translated _ hu hm hcard b hn hmax v (fun i => hmin.trans (hv i)) a hA
    (hupper.trans (exp_le_exp.mpr hbudget))

end
end GP.Comparison
