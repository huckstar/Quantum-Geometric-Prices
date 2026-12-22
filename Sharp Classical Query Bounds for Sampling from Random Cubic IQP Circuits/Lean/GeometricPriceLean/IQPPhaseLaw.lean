import GeometricPriceLean.IQPSmoothing
import GeometricPriceLean.IQPBox
import GeometricPriceLean.IQPCharacteristic

/-! A single uniform cubic tape generates a joint phase vector.
Its Fourier transform reduces to the scalar cubic characteristic function. -/

namespace GP.PhaseLaw
open MeasureTheory GP.Cubic GP.Moments
open scoped ENNReal
noncomputable section

variable {m : ℕ} {ι : Type} [Fintype ι]

def uniform (m : ℕ) : Measure (Tape m) :=
  (Fintype.card (Tape m) : ℝ≥0∞)⁻¹ • Measure.count

instance uniform_probability (m : ℕ) : IsProbabilityMeasure (uniform m) where
  measure_univ := by
    rw [uniform, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
    simpa using ENNReal.inv_mul_cancel (a := (Fintype.card (Tape m) : ℝ≥0∞))
      (by positivity) (by finiteness)

def law (b : ι → Site m → ℝ) : Measure (ι → ℝ) :=
  (uniform m).map fun X i => sumPhase (b i) X

instance law_probability (b : ι → Site m → ℝ) : IsProbabilityMeasure (law b) :=
  isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

theorem integral_uniform (f : Tape m → ℂ) :
    (∫ X, f X ∂uniform m) = (∑ X, f X) / Fintype.card (Tape m) := by
  rw [uniform, integral_smul_measure, integral_count]
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

theorem project (b : ι → Site m → ℝ) (ω : ι → ℝ) (X : Tape m) :
    ∑ i, ω i * sumPhase (b i) X = sumPhase (GP.Box.combine b ω) X := by
  simp only [sumPhase, GP.Box.combine, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem transform (b : ι → Site m → ℝ) (ω : ι → ℝ) :
    GP.Smoothing.transform (law b) ω = GP.Characteristic.phaseCF (GP.Box.combine b ω) := by
  unfold GP.Smoothing.transform law
  rw [integral_map (measurable_of_countable _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), integral_uniform]
  simp only [project, GP.Characteristic.phaseCF]

end
end GP.PhaseLaw
