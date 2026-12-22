import GeometricPriceLean.IQPPlateauTilt
import GeometricPriceLean.IQPPlateauSwap
import GeometricPriceLean.IQPPlateauMixLaw
import GeometricPriceLean.IQPPlateauAnalysis

/-!
# Realizing the limiting overlap with a positive bounded Lipschitz tilt

Choose a mixture within half the prescribed error of the infimum. The
tilt approximation is uniform over a class containing every event's
shift-probability function. This allows the optimizing event to depend
on the tilt selected by the approximation.
-/

noncomputable section
namespace GP.Plateau
open MeasureTheory ProbabilityTheory Set

theorem overlap_eq {g : ℝ → ℝ} (hg : Tilt g) :
    (∫ z, min (z^2) (F g z) ∂gaussianReal 0 1) =
      let S := {z : ℝ | F g z ≤ z^2}
      (∫ z in S, F g z ∂gaussianReal 0 1) + (1 - Target.law.real S) := by
  let S := {z : ℝ | F g z ≤ z^2}
  have hs : MeasurableSet S := measurableSet_le hg.F_continuous.measurable (by fun_prop)
  let sq := fun z : ℝ => z^2
  have hf : (fun z => min (z^2) (F g z)) =
      fun z => S.indicator (F g) z + Sᶜ.indicator sq z := by
    funext z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,indicator_of_not_mem (show z ∉ Sᶜ from fun h => h hz),add_zero,
        min_eq_right hz]
    · rw [indicator_of_not_mem hz,indicator_of_mem (mem_compl hz),zero_add,
        min_eq_left (not_le.mp hz).le]
  have hi : Integrable sq (gaussianReal 0 1) := Gaussian.integrable_pow _ _
  have ht : (∫ z in Sᶜ, sq z ∂gaussianReal 0 1) = 1 - Target.law.real S := by
    rw [← measureReal_univ_eq_one (μ := Target.law), ← measureReal_compl hs,
      target_sq hs.compl]
  rw [hf,integral_add (hg.F_integrable.indicator hs) (hi.indicator hs.compl),
    integral_indicator hs,integral_indicator hs.compl,ht]

theorem near {ε : ℝ} (he : 0 < ε) :
    ∃ g, Tilt g ∧ 1 - Variation.deltaQuarter Target.law - ε ≤
      ∫ z, min (z^2) (F g z) ∂gaussianReal 0 1 := by
  have heh : 0 < ε/2 := by positivity
  obtain ⟨_,⟨Q,ν,hQ,hν,hm,rfl⟩,hclose⟩ :=
    exists_lt_of_csInf_lt (Variation.admissible_nonempty Target.law)
      (lt_add_of_pos_right (Variation.deltaQuarter Target.law) heh)
  obtain ⟨g,hg,happrox⟩ := tilt_exists ν heh
  let S := {z : ℝ | F g z ≤ z^2}
  have hs : MeasurableSet S := measurableSet_le hg.F_continuous.measurable (by fun_prop)
  have hc : Q.real S - ε/2 ≤ (∫ z in S, F g z ∂gaussianReal 0 1) := by
    rw [mixture_event hm hs,swap g hg S hs]
    exact happrox (shifted S) (shifted_measurable hs) (fun _ =>
      ⟨measureReal_nonneg,measureReal_le_one⟩) (shifted_lipschitz hs)
  refine ⟨g,hg,?_⟩
  rw [overlap_eq hg]
  change _ ≤ (∫ z in S, F g z ∂gaussianReal 0 1) + (1 - Target.law.real S)
  linarith only [hclose,hc,Variation.event_le_tv Target.law Q hs]

end GP.Plateau
