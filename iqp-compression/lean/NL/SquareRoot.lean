import NL.Main

/-!
# A conditional square-root block reduction

The only new ensemble hypothesis is Coverage below. It asks for a uniform test
at high rank modulo a family of at most 2^p corrections fixed by the reference
input. In the proposed test these corrections are the core polar combinations.
They need not be linear in the index for this deduction.

This module proves the implication, including the second-moment cutoff,
the extra correction bits in the description of a tensor, and the exponent
calculation. It does not prove the new probe estimate.
-/

namespace GP.Nonlinear.SquareRoot
open Finset Module Submodule
open scoped Classical
noncomputable section

variable {n p k : ℕ}

/-- A family fixed by a single reference input. -/
abbrev Corrections (n p : ℕ) := CDir p → CMat n

def Low (B : Corrections n p) (f : CDir n →ₗ[ZMod 2] CMat n) (a : CDir n) : Prop :=
  ∃ z, (f a + B z).rank < 1000000000*p

/-- Along each of n generators, record the shift as well as the two factors. -/
abbrev Record (n p : ℕ) :=
  (Fin n → CDir n) × (Fin n → CDir p × Slices.Factors n (1000000000*p)) ×
  (Fin 12 → CDir n) × (Fin 12 → Fin n → CDir n)

def bits (n p : ℕ) := n^2 + n*p + 2000000000*p*n^2 + 12*n + 12*n^2

lemma record_card (n p : ℕ) :
    Fintype.card (Record n p) = 2^(bits n p) := by
  simp only [Record, Slices.Factors, CDir, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, ← pow_mul, ← pow_add]
  congr 1
  unfold bits
  ring

def Represents (B : Corrections n p) (f : CDir n →ₗ[ZMod 2] CMat n)
    (c : Record n p) : Prop :=
  span (ZMod 2) (Set.range c.1 ∪ Set.range c.2.2.1) = ⊤ ∧
  (∀ i, Slices.decodeFactors (c.2.1 i).2 = f (c.1 i) + B (c.2.1 i).1) ∧
  (∀ i, ∀ j k, c.2.2.2 i j k = f (c.2.2.1 i) j k)

lemma exists_record (B : Corrections n p) (hB : B 0 = 0)
    (f : CDir n →ₗ[ZMod 2] CMat n)
    (h : ∃ A : Finset (CDir n), 2^n ≤ 3000 * A.card ∧ ∀ a ∈ A, Low B f a) :
    ∃ c : Record n p, Represents B f c := by
  obtain ⟨A, hA, hlow⟩ := h
  obtain ⟨u,v,hu,hspan⟩ := Slices.directions A hA
  have hfac (i : Fin n) : ∃ g : CDir p × Slices.Factors n (1000000000*p),
      Slices.decodeFactors g.2 = f (u i) + B g.1 := by
    rcases hu i with h'|h'
    · obtain ⟨z,hz⟩ := hlow _ h'
      obtain ⟨g,hg⟩ := Slices.factors _ hz.le
      exact ⟨(z,g),hg⟩
    · have hzero : (f (u i) + B 0).rank ≤ 1000000000*p := by
        rw [h', map_zero, hB, add_zero, Matrix.rank_zero]
        exact Nat.zero_le _
      obtain ⟨g,hg⟩ := Slices.factors _ hzero
      exact ⟨(0,g),hg⟩
  choose g hg using hfac
  exact ⟨(u, g, v, fun i j k => f (v i) j k), hspan, hg, fun _ _ _ => rfl⟩

lemma unique {B : Corrections n p} {f g : CDir n →ₗ[ZMod 2] CMat n} {c : Record n p}
    (hf : Represents B f c) (hg : Represents B g c) : f = g := by
  apply LinearMap.ext_on hf.1
  rintro a (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact add_right_cancel ((hf.2.1 i).symm.trans (hg.2.1 i))
  · ext j k
    exact (hf.2.2 i j k).symm.trans (hg.2.2 i j k)

/-- The correction family may vary with the reference input. -/
theorem tensor_list_bound {ι : Type*} (s : Finset ι)
    (T : ι → CDir n →ₗ[ZMod 2] CMat n)
    (inj : Set.InjOn T (↑s : Set ι))
    (hgood : ∀ x ∈ s, ∃ B : Corrections n p, B 0 = 0 ∧ ∀ y ∈ s,
       ∃ A : Finset (CDir n), 2^n ≤ 3000 * A.card ∧ ∀ a ∈ A, Low B (T x - T y) a) :
    s.card ≤ 2^(bits n p) := by
  rcases s.eq_empty_or_nonempty with hs|⟨x,hx⟩
  · rw [hs, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨B,hB,hxy⟩ := hgood x hx
  have hy (y : s) : ∃ c : Record n p, Represents B (T x - T y) c :=
    exists_record B hB _ (hxy y y.property)
  choose code hcode using hy
  have hi : Function.Injective code := by
    intro a b h
    have ha := hcode a
    rw [h] at ha
    exact Subtype.ext (inj a.property b.property (sub_right_inj.mp (unique ha (hcode b))))
  simpa only [Fintype.card_coe, record_card] using Fintype.card_le_of_injective code hi

section Cutoff
variable {A Z U : Type*} [Fintype A] [Fintype Z] [Fintype U]
  [Nonempty A] [Nonempty Z] [Nonempty U] [DecidableEq A] [DecidableEq Z] [DecidableEq U]

/-- A score ≥ 27/25 on each input forces many directions, with a fixed
common truncation mask. No per-instance bound on the fourth moment. -/
theorem scored_directions (S : (A × Z) × U → ℝ)
    (bad : Finset ((A × Z) × U)) (good : Finset A)
    (hl : 2/25 + uavg (fun i => S i ^ 2) / 600 + 900 * frac bad ≤ uavg S)
    (hprobe : ∀ a ∉ good, ∃ s : Finset Z, 100000*s.card ≤ Fintype.card Z ∧
      ∀ z ∉ s, coreMean (fun i => masked bad S i ^ 2) (a,z) ≤ 10000000000 →
          coreMean (masked bad S) (a,z) ≤ 1/256) :
    Fintype.card A ≤ 3000 * good.card := by
  let T := masked bad S
  let K := coreMean T
  let V := coreMean (fun i => T i ^ 2)
  have hkv (a : A) (z : Z) : K (a,z) ^ 2 ≤ V (a,z) :=
    uavg_sq_le (fun u => T ((a,z),u))
  have hm : uavg S ≤ uavg (fun i => T i + S i ^ 2 / 3600 + 900 * mark bad i) := by
    apply uavg_mono
    intro i
    dsimp [T,masked,mark]
    split
    · nlinarith only [sq_nonneg (S i - 1800)]
    · nlinarith only [sq_nonneg (S i)]
  rw [uavg_add,uavg_add,uavg_div,uavg_mul,avg_mark] at hm
  have ht2 : uavg V ≤ uavg (fun i => S i ^ 2) := by
    have h : uavg V = uavg (fun i => T i ^ 2) := (uavg_prod (fun i => T i ^ 2)).symm
    rw [h]
    apply uavg_mono
    intro i
    dsimp [T,masked]
    split
    · simpa using sq_nonneg (S i)
    · exact le_rfl
  have hkp : uavg (fun a => uavg (fun z => K (a,z))) ≤
      uavg (fun a => 1/256 + uavg (fun z => V (a,z)) / 800 +
        200 * (mark good a + 1/100000)) := by
    apply uavg_mono
    intro a
    have hz : (0:ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
    obtain ⟨s,hc,hs⟩ : ∃ s : Finset Z, frac s ≤ mark good a + 1/100000 ∧
        ∀ z ∉ s, V (a,z) ≤ 10000000000 → K (a,z) ≤ 1/256 := by
      by_cases ha : a ∈ good
      · refine ⟨univ, ?_, fun z hn => False.elim (hn (mem_univ z))⟩
        simp [frac,mark,ha,div_self hz.ne']
      · obtain ⟨s,hc,hs⟩ := hprobe a ha
        refine ⟨s,?_,hs⟩
        simp only [frac,mark,if_neg ha,zero_add]
        apply (div_le_iff₀ hz).mpr
        have hc' : 100000 * (s.card : ℝ) ≤ Fintype.card Z := by exact_mod_cast hc
        linarith only [hc']
    have hf : uavg (fun z => K (a,z)) ≤
        uavg (fun z => 1/256 + V (a,z) / 800 + 200 * mark s z) := by
      apply uavg_mono
      intro z
      dsimp [mark]
      split
      · nlinarith only [sq_nonneg (K (a,z) - 400), hkv a z]
      · rename_i h
        by_cases hv : V (a,z) ≤ 10000000000
        · linarith only [hs z h hv, sq_nonneg (K (a,z)), hkv a z]
        · nlinarith only [hv, sq_nonneg (K (a,z) - 800), hkv a z]
    rw [uavg_add,uavg_add,uavg_const,uavg_div,uavg_mul,avg_mark] at hf
    linarith only [hf,hc]
  rw [uavg_add,uavg_add,uavg_const,uavg_div,uavg_mul,uavg_add,avg_mark,uavg_const] at hkp
  have heq : uavg T = uavg K := uavg_prod T
  rw [heq, uavg_prod K] at hm
  rw [uavg_prod V] at ht2
  have fb : 0 ≤ uavg (fun i => S i ^ 2) := by unfold uavg; positivity
  have hl' : 1/3000 ≤ frac good := by linarith only [hl,hm,ht2,hkp,fb]
  have ha : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card A : ℝ) ≤ 3000 * good.card := by linarith only [(le_div_iff₀ ha).mp hl']
  exact_mod_cast hc

end Cutoff

def second (b : Public n p) (bad : BadMask n p) (x y : CInput n p)
    (a : CDir n) (z : CDir p) : ℝ :=
  coreMean (fun i => masked (bad x)
    (offCorrelation (cubicPhase b x) (cubicPhase b y)) i ^ 2) (a,z)

/-- The uniform test needs only a one-sided conclusion where the local
second moment is small. It must hold simultaneously for every comparison
with the same side record and every direction outside the shifted rank ball. -/
def Probe (b : Public n p) (bad : BadMask n p) (x : CInput n p)
    (B : Corrections n p) : Prop :=
  ∀ y, cubicSide x = cubicSide y → ∀ a : CDir n,
    (∀ w, 1000000000*p ≤ ((cubicTensor x - cubicTensor y) a + B w).rank) →
    ∃ s : Finset (CDir p), 100000*s.card ≤ Fintype.card (CDir p) ∧
      ∀ z ∉ s, second b bad x y a z ≤ 10000000000 → coset b bad x y a z ≤ 1/256

/-- The unproved probabilistic input. No encoder or decoder occurs in it. -/
def Coverage (b : Public n p) : Prop :=
  ∃ G : Finset (CInput n p), 99 * Fintype.card (CInput n p) ≤ 100 * G.card ∧
    ∀ x ∈ G, ∃ B : Corrections n p, B 0 = 0 ∧ Probe b SpectralCubic.bad x B

variable {Z : Type*} [Fintype Z]

theorem many_slices (b : Public n p) (bad : BadMask n p) (x y : CInput n p)
    (Q : CPoint n p → ℝ)
    (hs : cubicSide x = cubicSide y) (hm : bad x = bad y)
    (hx : 27/25 ≤ phaseScore b bad x Q) (hy : 27/25 ≤ phaseScore b bad y Q)
    (B : Corrections n p) (h : Probe b bad x B) :
    ∃ A : Finset (CDir n), 2^n ≤ 3000 * A.card ∧
      ∀ a ∈ A, Low B (cubicTensor x - cubicTensor y) a := by
  classical
  let A := univ.filter fun a => Low B (cubicTensor x - cubicTensor y) a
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
    exact h y hs a (fun w => le_of_not_gt
      (fun hlt => ha (mem_filter.mpr ⟨mem_univ _, w, hlt⟩)))

/-- Finite, instance-dependent reduction from explicitly defined Walsh data
to the fixed-length bound for all deterministic encoders. -/
theorem finite_price (b : Public n p) (bad : BadMask n p)
    (hm : ∀ x y, cubicSide x = cubicSide y → bad x = bad y)
    (h2 : 2999/1000 ≤ uavg (fun x => uavg (fun i => law b x i ^ 2)))
    (h3 : uavg (fun x => uavg (fun i => law b x i ^ 3)) ≤ 1501/100)
    (h4 : uavg (fun x => uavg (fun h => offDeriv (cubicPhase b x) h ^ 4)) ≤ 60)
    (hb : uavg (fun x => frac (bad x)) ≤ 1/100000)
    (G : Finset (CInput n p)) (hg : 99 * Fintype.card (CInput n p) ≤ 100 * G.card)
    (hp : ∀ x ∈ G, ∃ B : Corrections n p, B 0 = 0 ∧ Probe b bad x B)
    (encode : CInput n p → Z) (Q : Z → CPoint n p → ℝ) (hz : Fintype.card Z ≤ 2^k)
    (he : uavg (fun x => densityTV (law b x) (Q (encode x))) ≤ 1/10) :
    (n+2*p).choose 3 ≤ k + 2*p*(n+2*p)^2 + bits n p + 7 := by
  classical
  let L := G.filter fun x => 27/25 ≤ phaseScore b bad x (Q (encode x))
  have hL : Fintype.card (CInput n p) ≤ 100 * L.card :=
    score_large (law b) (Q ∘ encode) (fun x => offDeriv (cubicPhase b x)) bad
      (fun _ => cubicWalsh_nonneg _) (fun _ => cubicWalsh_normalized _) h2 h3 h4 hb he G hg
  let d := bits n p
  have hs : L.card ≤ Fintype.card (Z × CSide n p) * 2^d := by
    refine count_by_message L (fun x => (encode x,cubicSide x)) ?_
    intro t ht hcoll
    apply tensor_list_bound t cubicTensor
    · exact fun x hxt y hyt et => cubic_injective (congrArg Prod.snd (hcoll x hxt y hyt)) et
    · intro x hxt
      obtain ⟨hxg,hxe⟩ := mem_filter.mp (ht hxt)
      obtain ⟨B,hB,hprobe⟩ := hp _ hxg
      refine ⟨B,hB,?_⟩
      intro y hyt
      obtain ⟨_,hye⟩ := mem_filter.mp (ht hyt)
      have hs' : cubicSide x = cubicSide y := congrArg Prod.snd (hcoll x hxt y hyt)
      have hc : encode x = encode y := congrArg Prod.fst (hcoll x hxt y hyt)
      rw [hc] at hxe
      exact many_slices b bad x y _ hs' (hm _ _ hs') hxe hye B hprobe
  rw [Fintype.card_prod, card_cSide] at hs
  rw [card_cInput] at hL
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  change _ ≤ 2^(k+2*p*(n+2*p)^2+d+7)
  rw [pow_add,pow_add,pow_add]
  have hl := hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz))
  omega

theorem overhead (m : ℕ) (hn : n ≤ m) (hp : 1 ≤ p)
    (hs : p^2 ≤ 100000000002^2*m) :
    (2*p*m^2 + bits n p + 7)^2 ≤ (4*10^20)^2 * m^5 := by
  have hm : 1 ≤ m := by
    by_contra! h
    have h0 : m = 0 := by omega
    rw [h0,mul_zero] at hs
    have h1 := Nat.pow_le_pow_left hp 2
    omega
  have h1 : 1 ≤ m^2 := Nat.one_le_pow _ _ hm
  have h2 : n ≤ m^2 := hn.trans (Nat.le_self_pow (by decide) _)
  have h3 : n^2 ≤ m^2 := Nat.pow_le_pow_left hn _
  have h4 := Nat.mul_le_mul_left p h3
  have h5 := Nat.mul_le_mul_left p h2
  have h6 := Nat.mul_le_mul_right (m^2) hp
  have h : 2*p*m^2 + bits n p + 7 ≤ 3000000000*p*m^2 := by
    unfold bits
    linarith only [h1,h2,h3,h4,h5,h6]
  calc
    _ ≤ (3000000000*p*m^2)^2 := Nat.pow_le_pow_left h 2
    _ = 3000000000^2 * p^2 * m^4 := by ring
    _ ≤ 3000000000^2 * (100000000002^2*m) * m^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = (3000000000*100000000002)^2 * m^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

/-- Conditional reduction for the physical output probabilities. The sole
probabilistic hypothesis is Coverage. The block size and finite lower cutoffs
are numerical hypotheses, independent of the public phase and code. -/
theorem price_tv (m : ℕ) (hpart : n+2*p = m) (hm : 2048 ≤ m)
    (hn : 18 ≤ n) (hp : 1 ≤ p) (hs : p^2 ≤ 100000000002^2*m)
    (b : CPoint n p → ZMod 2) (hb : SpectralCubic.Public b) (hcov : Coverage b)
    (encode : CInput n p → Z) (Q : Z → CPoint n p → ℝ) (hz : Fintype.card Z ≤ 2^k)
    (he : uavg (fun X => (∑ y, |iqpPMF b X y - Q (encode X) y|) / 2) ≤ 1/10) :
    (m.choose 3 - k)^2 ≤ (4*10^20)^2 * m^5 := by
  obtain ⟨G,hg,hprobe⟩ := hcov
  have hsize := Parameters.size_bound m hm
  rw [← hpart] at hsize
  obtain ⟨h2,h3⟩ := cubic_moments b hsize
  let Q' : Z → CPoint n p → ℝ := fun z y => (Fintype.card (CPoint n p) : ℝ) * Q z y
  have he' : uavg (fun x => densityTV (law b x) (Q' (encode x))) ≤ 1/10 := by
    simpa only [Q', iqpPMF_tv] using he
  have h := finite_price b SpectralCubic.bad (fun _ _ e => SpectralCubic.mask_same e)
    h2 h3 (SpectralCubic.fourth b hb) (SpectralCubic.bad_bound n p hn)
    G hg hprobe encode Q' hz he'
  rw [hpart] at h
  apply le_trans _ (overhead m (show n ≤ m by omega) hp hs)
  apply Nat.pow_le_pow_left
  omega

end
end GP.Nonlinear.SquareRoot
