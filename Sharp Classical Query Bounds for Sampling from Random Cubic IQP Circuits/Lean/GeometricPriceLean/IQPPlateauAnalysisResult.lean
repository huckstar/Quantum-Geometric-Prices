import GeometricPriceLean.IQPPlateauAnalysisRows
import GeometricPriceLean.IQPPlateauAnalysisNice

/-! The simultaneous moment estimates for normalization, averaging the
pair masks, and comparing their output to the target. -/

noncomputable section
namespace GP.Plateau
open MeasureTheory ProbabilityTheory Filter

theorem moments {g : ℝ → ℝ} (hg : Tilt g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, Moments m g ε := by
  have hn := uniform_one g (hg.nice_eval ()) he
  have hp := uniform_two (fun z w => g z * g w)
    ((hg.nice_eval (some ())).mul (hg.nice_eval none)) he
  have hc := (hg.nice_mix (some (some ())) (some none)).mul
    (hg.nice_mix (some (some ())) none)
  have hb := (hg.nice_mix (some ()) none).mul (hg.nice_F (some ()))
  have ht := uniform_three (fun z w v => g (α*z+w/2)*g (α*z+v/2)) hc
    (by simp_rw [integral_const_mul]; exact hb) he
  have hx := uniform_two (fun z w => g (α*z+w/2)*F g z) hb he
  have hs := uniform_one (fun z => (F g z)^2) (hg.nice_F ()).sq he
  have ho := uniform_one (fun z => min (z^2) (F g z)) (hg.nice_overlap ()) he
  have hpair : (∫ z, ∫ w, g z * g w ∂gaussianReal 0 1 ∂gaussianReal 0 1) = 1 := by
    simp_rw [integral_const_mul,hg.2.1,mul_one,hg.2.1]
  have hcross : (∫ z, ∫ w, g (α*z+w/2)*F g z ∂gaussianReal 0 1 ∂gaussianReal 0 1) =
      second g := by
    simp_rw [integral_mul_const,second,sq]
    rfl
  have hjoint : (∫ z, ∫ w, ∫ v, g (α*z+w/2)*g (α*z+v/2)
      ∂gaussianReal 0 1 ∂gaussianReal 0 1 ∂gaussianReal 0 1) = second g := by
    simp_rw [integral_const_mul]
    exact hcross
  filter_upwards [hn,hp,ht,hx,hs,ho] with m hm hp' ht' hx' hs' ho'
  rw [hg.2.1] at hm
  rw [hpair] at hp'
  rw [hjoint] at ht'
  rw [hcross] at hx'
  exact ⟨hm,hp',ht',hx',hs',ho'⟩

end GP.Plateau
