import NL.Weight
import NL.Moment

/-! Uniform control over all high-rank pairs. Each possible derivative
record fixes the weight, the pair and the cutoff before drawing the offset.
The union bound runs over the records, never over cubic inputs. -/
namespace GP.Nonlinear
open SpectralCubic Probe Finset
open scoped Classical
noncomputable section
variable {n p s d t : ℕ}

namespace Probe
def test (b : CPoint n p → ZMod 2) (R : CInput n p)
    (M Z : Amplify.Draw p (Offset n)) (Y : CInput n p) (a : CDir n) (z : CDir p)
    (A : Offset n) :=
  probeK (drawCore M) (pair b (R+shift M Z) Y a) (wt b R (R+shift M Z) a z) (offDiag A)

theorem same_test (b : CPoint n p → ZMod 2) (hb : SpectralCubic.Public b)
    (R : CInput n p) (M Z Z' : Amplify.Draw p (Offset n))
    (Y Y' : CInput n p) (a a' : CDir n)
    (hg : guess b (R+shift M Z) Y a = guess b (R+shift M Z') Y' a') (z : CDir p) :
    test b R M Z Y a z = test b R M Z' Y' a' z := by
  have ha : a = a' := congrArg Prod.fst hg
  subst a'
  have hx := code_inj b hb (X := R+shift M Z) (Y := R+shift M Z') (a := a)
    (congrArg (fun g => g.2.1) hg)
  have hy := code_inj b hb (X := Y) (Y := Y') (a := a) (congrArg (fun g => g.2.2) hg)
  funext A
  rw [test,test,wt_inj b hb R M Z Z' a hx z]
  have h1 : dp b (R+shift M Z) a = dp b (R+shift M Z') a := by funext x; rw [dp,dp,hx]
  have h2 : dp b Y a = dp b Y' a := by funext x; rw [dp,dp,hy]
  have h3 : pair b (R+shift M Z) Y a = pair b (R+shift M Z') Y' a := by
    funext i
    rw [pair,pair,h1,h2]
  rw [h3]

def exceptions (b : CPoint n p → ZMod 2) (R : CInput n p)
    (M : Amplify.Draw p (Offset n)) (g : Guess n p) (z : CDir p) :=
  univ.filter fun A : Offset n =>
    ∃ (Z : Amplify.Draw p (Offset n)) (Y : CInput n p) (a : CDir n),
      guess b (R+shift M Z) Y a = g ∧
      100*p ≤ ((cubicTensor (R+shift M Z) - cubicTensor Y) a).rank ∧
      1/256 ≤ |test b R M Z Y a z A|

theorem in_exceptions (b : CPoint n p → ZMod 2) (R : CInput n p)
    (M Z : Amplify.Draw p (Offset n)) (Y : CInput n p) (a : CDir n) (z : CDir p)
    (ha : 100*p ≤ ((cubicTensor (R+shift M Z) - cubicTensor Y) a).rank)
    (hv : 1/256 < test b R M Z Y a z (Z z)) :
    Z z ∈ exceptions b R M (guess b (R+shift M Z) Y a) z :=
  mem_filter.mpr ⟨mem_univ _,Z,Y,a,rfl,ha,le_trans hv.le (le_abs_self _)⟩

theorem exceptions_small (b : CPoint n p → ZMod 2) (hb : SpectralCubic.Public b)
    (hbudget : Moment.Budget n p s d) (R : CInput n p) (hr : Residual R)
    (M : Amplify.Draw p (Offset n)) (hm : GoodCore (drawCore M) s)
    (g : Guess n p) (z : CDir p) :
    (exceptions b R M g z).card * 2^d ≤ Fintype.card (Offset n) := by
  by_cases h : (exceptions b R M g z).Nonempty
  · obtain ⟨A,hA⟩ := h
    obtain ⟨Z,Y,a,hg,hi,-⟩ := (mem_filter.mp hA).2
    let X := R + shift M Z
    let D := (cubicTensor X - cubicTensor Y) a
    have hrk : 100*p ≤ Module.finrank (ZMod 2) (LinearMap.range (rowLinear D)) := by
      rw [rank_row]; exact hi
    obtain ⟨E,hE⟩ := pair_polar b hb X Y a
    have hv : (∑ A : Offset n, |test b R M Z Y a z A| ^ s) * 2^(d+8*s) ≤
        Fintype.card (Offset n) := by
      apply Moment.one_offset (P := pair b X Y a) (M := drawCore M)
        hbudget (wt_bound b hb R M Z a z)
      exact fun u V => hm _ _ u V E D hE hrk (expansion b hb R X hr a z)
    apply le_trans _ (Amplify.moment_bad _ hv)
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro A' hA'
    obtain ⟨Z',Y',a',hg',-,ht⟩ := (mem_filter.mp hA').2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [same_test b hb R M Z Z' Y Y' a a' (hg.trans hg'.symm)]
    exact ht
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
end Probe


private theorem amplify_card {a b c d t : ℕ} (h : a*(2^d)^t ≤ 2^c*b)
    (hi : c+8 ≤ d*t) : 256*a ≤ b := by
  rw [← pow_mul] at h
  have hv := (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0 < 2) hi)).trans h
  rw [pow_add _ c 8] at hv
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^c)
  convert hv using 1
  ring

set_option maxHeartbeats 500000 in
theorem offsets_good [Fintype (Amplify.Draw p (Offset n))]
    (b : CPoint n p → ZMod 2) (hb : SpectralCubic.Public b)
    (hbudget : Moment.Budget n p s d) (ht : t + 14 ≤ p)
    (hd : n+2*(1+(n+2*p)+(n+2*p)^2)+p*t+8 ≤ d*t)
    (R : CInput n p) (hr : Residual R) (M : Amplify.Draw p (Offset n))
    (hm : GoodCore (drawCore M) s) :
    256 * (univ.filter fun Z => ¬ ProbeOK b SpectralCubic.bad (R+shift M Z)).card ≤
      Fintype.card (Amplify.Draw p (Offset n)) := by
  let B := exceptions b R M
  have hu := Amplify.uniform_offset_bound ht B _ (exceptions_small b hb hbudget R hr M hm)
  rw [card_guess,← pow_add] at hu
  apply le_trans _ (amplify_card hu hd)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro Z hZ
  simp only [mem_filter,mem_univ,true_and]
  by_contra hf
  apply (mem_filter.mp hZ).2
  intro Y hy a ha
  let g := guess b (R+shift M Z) Y a
  refine ⟨Amplify.heavy B Z g,le_of_not_gt (fun e => hf ⟨g,e⟩),?_⟩
  intro z hz
  rw [test_identity b R Y M Z hy a z]
  apply le_of_not_gt
  intro h
  exact hz (mem_filter.mpr ⟨mem_univ _, in_exceptions b R M Z Y a z ha h⟩)

end
end GP.Nonlinear
