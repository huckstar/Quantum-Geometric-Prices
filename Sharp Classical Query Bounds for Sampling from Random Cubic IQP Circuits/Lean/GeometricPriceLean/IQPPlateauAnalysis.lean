import GeometricPriceLean.IQPPlateauBase
import GeometricPriceLean.IQPDesmooth
import GeometricPriceLean.IQPOrthoLaw

/-! Notation and analytic requirements for the pair-mask sampler. -/

noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Comparison GP.Paths GP.Moments
open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {m : ℕ} {g : ℝ → ℝ}

def UnitRow (r : Site m → ℝ) : Prop :=
  (∑ x, r x^2 = 1) ∧ (∀ x, |r x| ≤ flatBound m ((size m)^10))

def Orth (r s : Site m → ℝ) : Prop := ∑ x, r x * s x = 0

def second (g : ℝ → ℝ) := ∫ z, (F g z)^2 ∂gaussianReal 0 1

structure Moments (m : ℕ) (g : ℝ → ℝ) (ε : ℝ) : Prop where
  mean : ∀ (r : Site m → ℝ), UnitRow r →
    |(𝔼 X, g (sumPhase r X)) - 1| ≤ ε
  pair : ∀ (r s : Site m → ℝ), UnitRow r → UnitRow s → Orth r s →
    |(𝔼 X, g (sumPhase r X) * g (sumPhase s X)) - 1| ≤ ε
  joint : ∀ (r s t : Site m → ℝ), UnitRow r → UnitRow s → UnitRow t →
    Orth r s → Orth r t → Orth s t →
    |(𝔼 X, g (α*sumPhase r X + sumPhase s X/2) *
      g (α*sumPhase r X + sumPhase t X/2)) - second g| ≤ ε
  cross : ∀ (r s : Site m → ℝ), UnitRow r → UnitRow s → Orth r s →
    |(𝔼 X, g (α*sumPhase r X + sumPhase s X/2) * F g (sumPhase r X)) - second g| ≤ ε
  square : ∀ (r : Site m → ℝ), UnitRow r →
    |(𝔼 X, (F g (sumPhase r X))^2) - second g| ≤ ε
  overlap : ∀ (r : Site m → ℝ), UnitRow r →
    |(𝔼 X, min ((sumPhase r X)^2) (F g (sumPhase r X))) -
      (∫ z, min (z^2) (F g z) ∂gaussianReal 0 1)| ≤ ε

theorem α_pos : 0 < α := Real.sqrt_pos.mpr (by norm_num)

theorem α_le : α ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)

theorem Tilt.continuous (hg : Tilt g) : Continuous g := by
  obtain ⟨L,hL,_,hl⟩ := hg.2.2
  have hc : LipschitzWith ⟨L,hL.le⟩ g := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using hl
  exact hc.continuous

theorem Tilt.integrable (hg : Tilt g) : Integrable g (gaussianReal 0 1) := by
  obtain ⟨L,_,hb,_⟩ := hg.2.2
  refine (integrable_const L).mono' hg.continuous.aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  rw [Real.norm_eq_abs,abs_of_pos (hg.1 _)]
  exact hb z

theorem Tilt.slice (hg : Tilt g) (z : ℝ) :
    Integrable (fun w => g (α*z+w/2)) (gaussianReal 0 1) := by
  obtain ⟨L,_,hb,_⟩ := hg.2.2
  have hc := hg.continuous
  refine (integrable_const L).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ ?_)
  intro w
  rw [Real.norm_eq_abs,abs_of_pos (hg.1 _)]
  exact hb _

theorem Tilt.F_pos (hg : Tilt g) (z : ℝ) : 0 < F g z := by
  unfold F
  rw [integral_pos_iff_support_of_nonneg (fun w => (hg.1 _).le) (hg.slice z)]
  have he : Function.support (fun w => g (α*z+w/2)) = Set.univ :=
    Set.eq_univ_of_forall (fun _ => (hg.1 _).ne')
  rw [he,measure_univ]
  exact zero_lt_one

theorem Tilt.F_le (hg : Tilt g) {L : ℝ} (hb : ∀ x, g x ≤ L) (z : ℝ) : F g z ≤ L := by
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono (hg.slice z) (integrable_const L) (fun _ => hb _)

theorem Tilt.F_bound (hg : Tilt g) : ∃ L : ℝ, 0 < L ∧ ∀ z, F g z ≤ L := by
  obtain ⟨L,hL,hb,_⟩ := hg.2.2
  exact ⟨L,hL,hg.F_le hb⟩

theorem Tilt.F_lip (hg : Tilt g) {L : ℝ} (hL : 0 < L)
    (hl : ∀ x y, |g x - g y| ≤ L*|x-y|) (x y : ℝ) :
    |F g x - F g y| ≤ L*|x-y| := by
  rw [F,F,← integral_sub (hg.slice x) (hg.slice y),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := L*|x-y|) (ae_of_all _ ?_)).trans_eq (by simp)
  intro z
  rw [Real.norm_eq_abs]
  refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
  rw [add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_pos α_pos]
  exact mul_le_of_le_one_left (abs_nonneg _) α_le

theorem Tilt.F_continuous (hg : Tilt g) : Continuous (F g) := by
  obtain ⟨L,hL,_,hl⟩ := hg.2.2
  have hc : LipschitzWith ⟨L,hL.le⟩ (F g) := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using hg.F_lip hL hl
  exact hc.continuous

theorem Tilt.F_integrable (hg : Tilt g) : Integrable (F g) (gaussianReal 0 1) := by
  obtain ⟨L,_,hb⟩ := hg.F_bound
  refine (integrable_const L).mono' hg.F_continuous.aestronglyMeasurable (ae_of_all _ ?_)
  intro z
  rw [Real.norm_eq_abs,abs_of_pos (hg.F_pos _)]
  exact hb z

end GP.Plateau
