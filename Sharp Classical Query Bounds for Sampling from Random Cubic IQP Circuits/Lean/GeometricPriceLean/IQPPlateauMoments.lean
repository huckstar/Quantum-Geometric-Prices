import GeometricPriceLean.IQPPlateauRows
import GeometricPriceLean.IQPPlateauRead

/-! Matching pair masks. At a fixed label, disjoint pairs give orthogonal
residuals. For each fixed pair there are only four possibly dependent labels. -/
noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Paths GP.Adaptive GP.Single Finset MeasureTheory
open scoped BigOperators Classical
variable {m : ℕ} {g : ℝ → ℝ} {L ε : ℝ} {J : Type}

def weight (a : Site m → Bit) (A : J → Finset (Fin m)) (g : ℝ → ℝ)
    (i : J) (X : Tape m) (y : Site m) : ℝ :=
  g (GP.Moments.sumPhase (part a y (A i)) X)

theorem bounds [DecidableEq J] (a : Site m → Bit) (A : J → Finset (Fin m)) (ha : ∀ i, (A i).card = 2)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hg : Tilt g) (hb : ∀ x, g x ≤ L) (he : 0 < ε) (h : Moments m g ε)
    (hu : 64 ≤ Comparison.size m) :
    Masks.Moments (weight a A g) (fun X y => F g (amp a X y))
      (fun i y z => if z ∈ Face.face (A i) y then L^2 else 0)
      (fun i j => if i = j then L^2 else 0) (second g) ε := by
  have hl : 0 ≤ L := (hg.1 0).le.trans (hb 0)
  have hw (i j : J) (y z : Site m) :
      (𝔼 X, weight a A g i X y * weight a A g j X z) ≤ L^2 := by
    rw [sq]
    exact expect_le univ_nonempty fun _ _ => mul_le_mul (hb _) (hb _) (hg.1 _).le hl
  have hs : 0 ≤ second g := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨fun _ _ _ => hg.1 _,?_,?_,?_,?_,?_⟩
  · intro i y
    unfold weight
    linarith only [(abs_le.mp (h.mean _ (unit_part a y _ (ha i) hu))).1]
  · intro i y z
    split
    · linarith only [hw i i y z,he]
    · rename_i hz
      unfold weight
      linarith only [(abs_le.mp (h.pair _ _ (unit_part a y _ (ha i) hu)
        (unit_part a z _ (ha i) hu) (orth_labels a y _ z hz))).2]
  · intro i j
    rw [expect_comm]
    refine expect_le univ_nonempty fun y _ => ?_
    split
    · linarith only [hw i j y y,hs,he]
    · rename_i hij
      simp only [weight,sum_combine,add_zero]
      exact sub_le_iff_le_add'.mp (abs_le.mp (h.joint _ _ _ (unit_vec a y hu)
        (unit_rest a y _ (ha i) hu) (unit_rest a y _ (ha j) hu)
        (orth_rest a y _ (ha i)) (orth_rest a y _ (ha j))
        (orth_two a y _ _ (ha i) (ha j) (hd i j hij)))).2
  · intro i
    rw [expect_comm]
    refine le_expect univ_nonempty fun y _ => ?_
    simp only [weight,sum_combine,amp]
    linarith only [(abs_le.mp (h.cross _ _ (unit_vec a y hu) (unit_rest a y _ (ha i) hu)
      (orth_rest a y _ (ha i)))).1]
  · rw [expect_comm]
    refine expect_le univ_nonempty fun y _ => ?_
    exact sub_le_iff_le_add'.mp (abs_le.mp (h.square _ (unit_vec a y hu))).2

end GP.Plateau
