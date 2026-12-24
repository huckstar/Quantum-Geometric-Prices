import NL.Score
import NL.Polar

/-! A concrete fixed-length conclusion. The only ensemble estimates needed
are mean spectral moments, a tail mask and a simultaneous probe test.
All message centers, all encoders and all their fibers are quantified here. -/
namespace GP.Nonlinear
open Finset
noncomputable section
variable {n p k : ℕ} {Z : Type*} [Fintype Z]

abbrev Public (n p : ℕ) := CPoint n p → ZMod 2
abbrev BadMask (n p : ℕ) := CInput n p → Finset (CPoint n p)

def law (b : Public n p) (x : CInput n p) := cubicWalsh (cubicPhase b x)

def coset (b : Public n p) (bad : BadMask n p) (x y : CInput n p)
    (a : CDir n) (z : CDir p) :=
  coreMean (masked (bad x) (offCorrelation (cubicPhase b x) (cubicPhase b y))) (a,z)

/-- A condition on a single input's probe family, independent of the encoder. -/
def ProbeOK (b : Public n p) (bad : BadMask n p) (x : CInput n p) : Prop :=
  ∀ y, cubicSide x = cubicSide y → ∀ a : CDir n,
    100*p ≤ ((cubicTensor x - cubicTensor y) a).rank →
    ∃ s : Finset (CDir p), 12000*s.card ≤ Fintype.card (CDir p) ∧
      ∀ z ∉ s, coset b bad x y a z ≤ 1/256

def phaseScore (b : Public n p) (bad : BadMask n p) (x : CInput n p) (Q : CPoint n p → ℝ) :=
  score (law b x) Q (offDeriv (cubicPhase b x)) (bad x)

theorem many_slices (b : Public n p) (bad : BadMask n p) (x y : CInput n p)
    (Q : CPoint n p → ℝ)
    (hs : cubicSide x = cubicSide y) (hm : bad x = bad y)
    (hx : 27/25 ≤ phaseScore b bad x Q) (hy : 27/25 ≤ phaseScore b bad y Q)
    (h : ProbeOK b bad x) :
    ∃ A : Finset (CDir n), 2^n ≤ 3000 * A.card ∧
      ∀ a ∈ A, ((cubicTensor x - cubicTensor y) a).rank < 100*p := by
  classical
  let A := univ.filter fun a => ((cubicTensor x - cubicTensor y) a).rank < 100*p
  refine ⟨A,?_,fun _ ha => (mem_filter.mp ha).2⟩
  rw [← show Fintype.card (CDir n) = 2 ^ n by simp [CDir,ZMod.card]]
  let S := offCorrelation (cubicPhase b x) (cubicPhase b y)
  apply scored_directions S (bad x) A
  · unfold phaseScore at hx hy
    rw [← hm] at hy
    have hv := score_pair _ _ Q _ _ _ (cubicWalsh_nonneg (cubicPhase b x))
      (cubicWalsh_nonneg (cubicPhase b y)) hx hy
    dsimp only [S]
    rw [cubic_parseval]
    unfold offCorrelation
    unfold law at hv
    linarith only [hv]
  · intro a ha
    exact h y hs a (le_of_not_gt (fun hlt => ha (mem_filter.mpr ⟨mem_univ _, hlt⟩)))

/-- Finite, instance-dependent reduction from explicitly defined Walsh data
to the fixed-length bound for all deterministic encoders. -/
theorem finite_price (b : Public n p) (bad : BadMask n p)
    (hm : ∀ x y, cubicSide x = cubicSide y → bad x = bad y)
    (h2 : 2999/1000 ≤ uavg (fun x => uavg (fun i => law b x i ^ 2)))
    (h3 : uavg (fun x => uavg (fun i => law b x i ^ 3)) ≤ 1501/100)
    (h4 : uavg (fun x => uavg (fun h => offDeriv (cubicPhase b x) h ^ 4)) ≤ 60)
    (hb : uavg (fun x => frac (bad x)) ≤ 1/100000)
    (G : Finset (CInput n p)) (hg : 99 * Fintype.card (CInput n p) ≤ 100 * G.card)
    (hp : ∀ x ∈ G, ProbeOK b bad x)
    (encode : CInput n p → Z) (Q : Z → CPoint n p → ℝ) (hz : Fintype.card Z ≤ 2^k)
    (he : uavg (fun x => densityTV (law b x) (Q (encode x))) ≤ 1/10) :
    (n+2*p).choose 3 ≤ k + 2*p*(n+2*p)^2 + (n^2+200*p*n^2+12*n+12*n^2) + 7 := by
  classical
  let L := G.filter fun x => 27/25 ≤ phaseScore b bad x (Q (encode x))
  have hL : Fintype.card (CInput n p) ≤ 100 * L.card :=
    score_large (law b) (Q ∘ encode) (fun x => offDeriv (cubicPhase b x)) bad
      (fun _ => cubicWalsh_nonneg _) (fun _ => cubicWalsh_normalized _) h2 h3 h4 hb he G hg
  let d := n^2+200*p*n^2+12*n+12*n^2
  have hs : L.card ≤ Fintype.card (Z × CSide n p) * 2^d := by
    refine count_by_message L (fun x => (encode x,cubicSide x)) ?_
    intro t ht hcoll
    apply tensor_list_bound t cubicTensor
    · exact fun x hxt y hyt et => cubic_injective (congrArg Prod.snd (hcoll x hxt y hyt)) et
    · intro x hxt y hyt
      obtain ⟨hxg,hxe⟩ := mem_filter.mp (ht hxt)
      obtain ⟨_,hye⟩ := mem_filter.mp (ht hyt)
      have hs' : cubicSide x = cubicSide y := congrArg Prod.snd (hcoll x hxt y hyt)
      have hc : encode x = encode y := congrArg Prod.fst (hcoll x hxt y hyt)
      rw [hc] at hxe
      exact many_slices b bad x y _ hs' (hm _ _ hs') hxe hye (hp _ hxg)
  rw [Fintype.card_prod, card_cSide] at hs
  rw [card_cInput] at hL
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  change _ ≤ 2^(k+2*p*(n+2*p)^2+d+7)
  rw [pow_add,pow_add,pow_add]
  have hl := hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz))
  omega

end
end GP.Nonlinear
