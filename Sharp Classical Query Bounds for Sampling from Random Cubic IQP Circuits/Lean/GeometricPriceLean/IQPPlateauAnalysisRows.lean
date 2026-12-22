import GeometricPriceLean.IQPPlateauAnalysisTransfer

/-! Comparison on one, two and three rows, in the order of iterated
Gaussian integration used for the conditional moments. -/

noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Moments GP.Pisier
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

variable {m : ℕ} {ι : Type} [Fintype ι] {ε : ℝ}

private theorem integral_one (g : ℝ → ℝ) :
    (∫ z, g (z ()) ∂standard Unit) = ∫ z, g z ∂gaussianReal 0 1 :=
  (measurePreserving_piUnique (fun _ : Unit => gaussianReal 0 1)).integral_comp' g

private theorem peel {f : (Option ι → ℝ) → ℝ} (hf : Nice f) :
    (∫ z, f z ∂standard (Option ι)) =
      ∫ z, ∫ w, f (fun i => i.elim w z) ∂gaussianReal 0 1 ∂standard ι := by
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm
  have hp : MeasurePreserving e ((standard ι).prod (gaussianReal 0 1))
      (standard (Option ι)) :=
    ⟨e.measurable, Measure.pi_map_piOptionEquivProd (fun _ : Option ι => gaussianReal 0 1)⟩
  have hi := (hp.integrable_comp hf.measurable.aestronglyMeasurable).mpr (hf.integrable _)
  rw [← hp.integral_comp' f,integral_prod (fun x => f (e x)) hi]
  have h (x : ι → ℝ) (y : ℝ) : e (x,y) = (fun i => i.elim y x) := by
    funext i
    cases i <;> rfl
  simp_rw [h]

theorem Orth.symm {r s : Site m → ℝ} (h : Orth r s) : Orth s r := by
  simpa only [Orth,mul_comm] using h

theorem uniform_one (g : ℝ → ℝ) (hg : Nice (fun z : Unit → ℝ => g (z ())))
    (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r : Site m → ℝ, UnitRow r →
      |(𝔼 X, g (sumPhase r X)) - (∫ z, g z ∂gaussianReal 0 1)| ≤ ε := by
  filter_upwards [uniform hg he] with m h
  intro r hr
  rw [← integral_one g]
  exact h (fun _ => r) (fun _ => hr) (fun i j hij => (hij (Subsingleton.elim i j)).elim)

theorem uniform_two (g : ℝ → ℝ → ℝ)
    (hg : Nice (fun z : Option Unit → ℝ => g (z (some ())) (z none)))
    (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r s : Site m → ℝ, UnitRow r → UnitRow s → Orth r s →
      |(𝔼 X, g (sumPhase r X) (sumPhase s X)) -
        (∫ z, ∫ w, g z w ∂gaussianReal 0 1 ∂gaussianReal 0 1)| ≤ ε := by
  filter_upwards [uniform hg he] with m h
  intro r s hr hs hrs
  let b (i : Option Unit) := i.elim s (fun _ => r)
  have hn : ∀ i, UnitRow (b i) := by rintro (_|_); exact hs; exact hr
  have ho : ∀ i j, i ≠ j → Orth (b i) (b j) := by
    rintro (_|⟨⟩) (_|⟨⟩) hij
    · exact (hij rfl).elim
    · exact hrs.symm
    · exact hrs
    · exact (hij rfl).elim
  specialize h b hn ho
  rw [peel hg] at h
  rw [← integral_one (fun z => ∫ w, g z w ∂gaussianReal 0 1)]
  exact h

theorem uniform_three (g : ℝ → ℝ → ℝ → ℝ)
    (hg : Nice (fun z : Option (Option Unit) → ℝ =>
      g (z (some (some ()))) (z (some none)) (z none)))
    (hi : Nice (fun z : Option Unit → ℝ =>
      ∫ t, g (z (some ())) (z none) t ∂gaussianReal 0 1))
    (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r s t : Site m → ℝ, UnitRow r → UnitRow s → UnitRow t →
      Orth r s → Orth r t → Orth s t →
      |(𝔼 X, g (sumPhase r X) (sumPhase s X) (sumPhase t X)) -
       (∫ z, ∫ w, ∫ v, g z w v ∂gaussianReal 0 1 ∂gaussianReal 0 1 ∂gaussianReal 0 1)| ≤ ε := by
  filter_upwards [uniform hg he] with m h
  intro r s t hr hs ht hrs hrt hst
  let b (i : Option (Option Unit)) := i.elim t (fun j => j.elim s (fun _ => r))
  have hn : ∀ i, UnitRow (b i) := by rintro (_|(_|_)); exact ht; exact hs; exact hr
  have ho : ∀ i j, i ≠ j → Orth (b i) (b j) := by
    rintro (_|(_|⟨⟩)) (_|(_|⟨⟩)) hij
    · exact (hij rfl).elim
    · exact hst.symm
    · exact hrt.symm
    · exact hst
    · exact (hij rfl).elim
    · exact hrs.symm
    · exact hrt
    · exact hrs
    · exact (hij rfl).elim
  specialize h b hn ho
  rw [peel hg] at h
  change |(𝔼 X, g (sumPhase r X) (sumPhase s X) (sumPhase t X)) -
    (∫ z, ∫ v, g (z (some ())) (z none) v ∂gaussianReal 0 1 ∂standard (Option Unit))| ≤ ε at h
  rw [peel hi] at h
  rw [← integral_one (fun z => ∫ w, ∫ v, g z w v ∂gaussianReal 0 1 ∂gaussianReal 0 1)]
  exact h

end GP.Plateau
