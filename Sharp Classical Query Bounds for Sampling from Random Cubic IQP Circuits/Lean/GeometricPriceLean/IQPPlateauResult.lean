import GeometricPriceLean.IQPPlateauMoments
import GeometricPriceLean.IQPPlateauTV
import GeometricPriceLean.IQPPlateauMix
import GeometricPriceLean.IQPPlateauBounds
import GeometricPriceLean.IQPPlateauAnalysisResult
import GeometricPriceLean.IQPSharp
import GeometricPriceLean.IQPThresholdLimits

/-! The first plateau for actual coordinate strategies. -/
noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Paths GP.Adaptive GP.Single Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

/-- A sampler leaving every triple through a chosen pair unread. -/
theorem achieve {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ a : Site m → Bit, ∃ s : Sharp.Sampler m,
      (m-2) + Sharp.reads m s ≤ m.choose 3 ∧
      Sharp.error a s ≤ Variation.deltaQuarter Target.law + ε := by
  let t := ε/5
  have ht : 0 < t := by unfold t; positivity
  let η := min t (t^2/5)
  have he' : 0 < η := lt_min ht (by positivity)
  have hη : η ≤ t := min_le_left _ _
  have hs : η ≤ t^2/5 := min_le_right _ _
  obtain ⟨g,hg,hnear⟩ := near ht
  obtain ⟨L,_,hb,_⟩ := hg.2.2
  filter_upwards [Comparison.size_grows.eventually_ge_atTop 64, moments hg he',
    exceptions L he'] with m hu h hx
  intro a
  obtain ⟨hm,h1,h2⟩ := hx
  letI : Nonempty (Fin (m/2)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨A,ha,hd⟩ := pairs m
  have b := bounds a A ha hd hg hb he' h hu
  obtain ⟨s,hcost,hlaw⟩ := build A ha (weight a A g) b.pos (fun j X y =>
    congrArg g (seen_part a y (A j) X))
  refine ⟨s,hcost,?_⟩
  letI := s.inst
  have hdist : Masks.distance (Lower.law s.μ s.t) (fun X y => F g (amp a X y)) ≤ t + t := by
    rw [hlaw]
    refine (Masks.label_bound b).trans (add_le_add ?_ ?_)
    · apply Real.sqrt_le_iff.mpr
      exact ⟨ht.le,by linarith only [he',hs,h1 A ha]⟩
    · apply Real.sqrt_le_iff.mpr
      exact ⟨ht.le, (add_le_add h2 (le_refl (4*η))).trans (show η + 4*η ≤ t^2 by linarith only [hs])⟩
  have hover : 1 - Variation.deltaQuarter Target.law - t - η ≤
      (𝔼 X, 𝔼 y, min ((amp a X y)^2) (F g (amp a X y))) := by
    rw [expect_comm]
    refine le_expect univ_nonempty fun y _ => ?_
    unfold amp
    linarith only [hnear,(abs_le.mp (h.overlap _ (unit_vec a y hu))).1]
  refine (tv_bound a s g).trans ?_
  exact le_trans (add_le_add (sub_le_sub_left hover _) hdist)
    (by linarith only [he,hη,show t = ε/5 from rfl])

end GP.Plateau

namespace GP.Sharp
open GP.Cubic GP.Paths GP.Adaptive GP.Threshold Filter

/-- Optimal mean TV converges uniformly over all signs and the entire first plateau. -/
theorem plateau {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ∀ m, Site m → Bit) (d : ℕ),
      dPlus m ≤ d → d ≤ m-2 → |best a m d - Variation.deltaQuarter Target.law| < ε := by
  filter_upwards [Plateau.achieve (half_pos he),profile_lower DualTest.test (half_pos he)]
    with m h₁ h₂
  intro a d hd hlo
  obtain ⟨s,hs,he'⟩ := h₁ (a m)
  have hcost := (Nat.add_le_add_right hlo (reads m s)).trans hs
  have hl := h₂ a d hd (Nat.le_of_add_right_le hcost)
  have hb : BddBelow (eligibleErrors reads (err a) m d) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact error_nonneg _ _
  have hu : best a m d ≤ Variation.deltaQuarter Target.law + ε/2 :=
    (csInf_le hb ⟨s,hcost,rfl⟩).trans he'
  exact abs_lt.mpr ⟨by linarith only [hl,he], by linarith only [hu,he]⟩

theorem limit_quarter (a : ∀ m, Site m → Bit) (d : ℕ → ℕ)
    (hd : ∀ᶠ m in atTop, dPlus m ≤ d m ∧ d m ≤ m-2) :
    Tendsto (fun m => best a m (d m)) atTop (nhds (Variation.deltaQuarter Target.law)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [hd,plateau he] with m h hp
  rw [Real.dist_eq]
  exact hp a (d m) h.1 h.2

end GP.Sharp
