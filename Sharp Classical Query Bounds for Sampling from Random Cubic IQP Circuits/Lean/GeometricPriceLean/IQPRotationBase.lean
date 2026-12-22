import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Integral.Pi

/-! # Standard independent Gaussian vectors and the rotation of two copies -/

noncomputable section
namespace GP.Pisier
open MeasureTheory ProbabilityTheory

def standard (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

instance standard_probability (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (standard ι) := by
  unfold standard
  infer_instance

def rotate {ι : Type} (t : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  ((fun i => Real.cos t * z.1 i + Real.sin t * z.2 i),
   (fun i => -Real.sin t * z.1 i + Real.cos t * z.2 i))

theorem rotate_continuous {ι : Type} (t : ℝ) : Continuous (rotate (ι := ι) t) := by
  unfold rotate
  fun_prop

end GP.Pisier
