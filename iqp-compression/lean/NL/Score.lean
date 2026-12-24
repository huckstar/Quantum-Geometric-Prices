import NL.Encoder
import NL.SpectralWalsh
import NL.Cubic

/-! A first-moment variant. The score depends on the decoder only through
pointwise TV loss. A single good set suffices, avoiding concentration of the
per-instance spectral moments. -/
namespace GP.Nonlinear
open Finset
noncomputable section

variable {X Y A Z U : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype Z] [Fintype U]

def frac (s : Finset X) := (s.card : ℝ) / Fintype.card X
def mark [DecidableEq X] (s : Finset X) (x : X) : ℝ := if x ∈ s then 1 else 0

lemma avg_mark [DecidableEq X] (s : Finset X) : uavg (mark s) = frac s := uavg_ind s

lemma sharp_cubic_control (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 + y^2 ≤ 2 * (x*y) + 4 * |x-y| + (x^3 + y^3)/16 := by
  have h1 : |x-y| ^ 3 ≤ x^3 + y^3 := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have h2 : -(x-y) ≤ y := by linarith
      have h3 : 0 ≤ -(x-y) := by linarith
      exact le_trans (pow_le_pow_left₀ h3 h2 3) (le_add_of_nonneg_left (pow_nonneg hx 3))
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_trans (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self x hy) 3)
        (le_add_of_nonneg_right (pow_nonneg hy 3))
  have h2 := mul_nonneg (abs_nonneg (x-y)) (sq_nonneg (|x-y| - 8))
  nlinarith only [h1, h2, sq_abs (x-y)]

def score (W Q D : Y → ℝ) (bad : Finset Y) : ℝ :=
  uavg (fun y => W y ^ 2) - uavg (fun y => W y ^ 3) / 16 - 8 * densityTV W Q -
  uavg (fun y => D y ^ 4) / 600 - 900 * frac bad

theorem score_bound (W Q D : Y → ℝ) (bad : Finset Y) (hw : ∀ y, 0 ≤ W y)
    (hn : uavg W = 1) : score W Q D bad ≤ 4 := by
  have h : uavg (fun y => W y ^ 2 - W y ^ 3 / 16) ≤ uavg (fun y => 4 * W y) := by
    apply uavg_mono
    intro y
    nlinarith only [mul_nonneg (hw y) (sq_nonneg (W y - 8))]
  rw [uavg_sub,uavg_div,uavg_mul,hn] at h
  have h1 : 0 ≤ densityTV W Q := by unfold densityTV uavg; positivity
  have h2 : 0 ≤ uavg (fun y => D y ^ 4) := by unfold uavg; positivity
  have h3 : 0 ≤ frac bad := by unfold frac; positivity
  unfold score
  linarith only [h,h1,h2,h3]

theorem score_large [Nonempty X] (W Q D : X → Y → ℝ) (bad : X → Finset Y)
    (hw : ∀ x y, 0 ≤ W x y) (hn : ∀ x, uavg (W x) = 1)
    (h2 : 2999/1000 ≤ uavg (fun x => uavg (fun i => W x i^2)))
    (h3 : uavg (fun x => uavg (fun i => W x i^3)) ≤ 1501/100)
    (h4 : uavg (fun x => uavg (fun i => D x i^4)) ≤ 60)
    (hb : uavg (fun x => frac (bad x)) ≤ 1/100000)
    (he : uavg (fun x => densityTV (W x) (Q x)) ≤ 1/10)
    (G : Finset X) (hg : 99 * Fintype.card X ≤ 100 * G.card) :
    Fintype.card X ≤ 100 * (G.filter fun x => 27/25 ≤ score (W x) (Q x) (D x) (bad x)).card := by
  classical
  let S x := score (W x) (Q x) (D x) (bad x)
  let L := G.filter fun x => 27/25 ≤ S x
  have hlow : 57/50 ≤ uavg S := by
    dsimp only [S,score]
    simp only [uavg_sub,uavg_div,uavg_mul]
    linarith only [h2,h3,h4,hb,he]
  have hup : uavg S ≤ uavg (fun x => 27/25 + 73/25 * (mark L x + (1 - mark G x))) := by
    apply uavg_mono
    intro x
    have sh : S x ≤ 4 := score_bound _ _ _ _ (hw x) (hn x)
    by_cases hx : x ∈ G
    · by_cases hxl : 27/25 ≤ S x
      · simp only [mark,L,mem_filter,hx,hxl,and_self,if_true]
        linarith only [sh]
      · simp only [mark,L,mem_filter,hx,hxl,true_and,if_false,if_true]
        linarith only [hxl]
    · simp only [mark,L,mem_filter,hx,false_and,if_false]
      linarith only [sh]
  rw [uavg_add,uavg_const,uavg_mul,uavg_add,uavg_sub,uavg_const,avg_mark,avg_mark] at hup
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hgf : (99:ℝ)/100 ≤ frac G := by
    apply (le_div_iff₀ hp).mpr
    have hgg : 99 * (Fintype.card X : ℝ) ≤ 100 * G.card := by exact_mod_cast hg
    linarith
  have hl : (1:ℝ)/100 ≤ frac L := by linarith only [hlow,hup,hgf]
  have hc : (Fintype.card X : ℝ) ≤ 100 * L.card := by linarith only [(le_div_iff₀ hp).mp hl]
  exact_mod_cast hc

theorem score_pair (W V Q D E : Y → ℝ) (bad : Finset Y)
    (hw : ∀ y, 0 ≤ W y) (hv : ∀ y, 0 ≤ V y)
    (hs : 27/25 ≤ score W Q D bad) (ht : 27/25 ≤ score V Q E bad) :
    27/25 + uavg (fun i => (D i * E i)^2) / 600 + 900 * frac bad ≤
       uavg (fun y => W y * V y) := by
  have h := uavg_mono (fun i => sharp_cubic_control (W i) (V i) (hw i) (hv i))
  simp only [uavg_add,uavg_mul,uavg_div] at h
  have tr : uavg (fun i => |W i - V i|) ≤ uavg (fun i => |W i-Q i| + |V i-Q i|) := by
    apply uavg_mono
    intro i
    rw [abs_sub_comm (V i) (Q i)]
    exact abs_sub_le _ _ _
  rw [uavg_add] at tr
  have h4 : uavg (fun i => (D i * E i)^2) ≤ uavg (fun i => (D i^4 + E i^4)/2) := by
    apply uavg_mono
    intro i
    nlinarith only [sq_nonneg (D i ^ 2 - E i ^ 2)]
  rw [uavg_div, uavg_add] at h4
  unfold score densityTV at hs ht
  linarith only [h,tr,h4,hs,ht]

end
end GP.Nonlinear

namespace GP.Nonlinear
open Finset
noncomputable section
variable {A Z U : Type*} [Fintype A] [Fintype Z] [Fintype U]
  [Nonempty A] [Nonempty Z] [Nonempty U] [DecidableEq A] [DecidableEq Z] [DecidableEq U]

def masked {V : Type*} [DecidableEq V] (bad : Finset V) (f : V → ℝ) (i : V) :=
  if i ∈ bad then 0 else f i

/-- A score ≥ 27/25 on each input forces many directions, with a fixed
common truncation mask. No per-instance bound on the fourth moment. -/
theorem scored_directions (S : (A × Z) × U → ℝ)
    (bad : Finset ((A × Z) × U)) (good : Finset A)
    (hl : 2/25 + uavg (fun i => S i ^ 2) / 600 + 900 * frac bad ≤ uavg S)
    (hprobe : ∀ a ∉ good, ∃ s : Finset Z, 12000*s.card ≤ Fintype.card Z ∧
      ∀ z ∉ s, coreMean (masked bad S) (a,z) ≤ 1/256) :
    Fintype.card A ≤ 3000 * good.card := by
  let T := masked bad S
  let K := coreMean T
  have hm : uavg S ≤ uavg (fun i => T i + S i ^ 2 / 3600 + 900 * mark bad i) := by
    apply uavg_mono
    intro i
    dsimp [T,masked,mark]
    split
    · nlinarith only [sq_nonneg (S i - 1800)]
    · nlinarith only [sq_nonneg (S i)]
  rw [uavg_add,uavg_add,uavg_div,uavg_mul,avg_mark] at hm
  have ht2 : uavg (fun i => K i ^ 2) ≤ uavg (fun i => S i ^ 2) := by
    apply le_trans _ (show uavg (fun i => T i ^ 2) ≤ uavg (fun i => S i ^ 2) from
      uavg_mono fun i => by
        dsimp [T,masked]; split
        · simpa using sq_nonneg (S i)
        · exact le_rfl)
    rw [uavg_prod (f := fun i => T i ^ 2)]
    exact uavg_mono fun az => uavg_sq_le (fun u => T (az,u))
  have hkp : uavg (fun a => uavg (fun z => K (a,z))) ≤
      uavg (fun a => 1/256 + uavg (fun z => K (a,z) ^ 2) / 720 +
        180 * (mark good a + 1/12000)) := by
    apply uavg_mono
    intro a
    have hz : (0:ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
    obtain ⟨s,hc,hs⟩ : ∃ s : Finset Z, frac s ≤ mark good a + 1/12000 ∧
        ∀ z ∉ s, K (a,z) ≤ 1/256 := by
      by_cases ha : a ∈ good
      · refine ⟨univ, ?_, fun z hn => False.elim (hn (mem_univ z))⟩
        simp [frac,mark,ha,div_self hz.ne']
      · obtain ⟨s,hc,hs⟩ := hprobe a ha
        refine ⟨s,?_,hs⟩
        simp only [frac,mark,if_neg ha,zero_add]
        apply (div_le_iff₀ hz).mpr
        have hc' : 12000 * (s.card : ℝ) ≤ Fintype.card Z := by exact_mod_cast hc
        linarith only [hc']
    have hf : uavg (fun z => K (a,z)) ≤
        uavg (fun z => 1/256 + K (a,z)^2 / 720 + 180 * mark s z) := by
      apply uavg_mono
      intro z
      dsimp [mark]
      split
      · nlinarith only [sq_nonneg (K (a,z) - 360)]
      · rename_i h
        linarith only [hs z h, sq_nonneg (K (a,z))]
    rw [uavg_add,uavg_add,uavg_const,uavg_div,uavg_mul,avg_mark] at hf
    linarith only [hf,hc]
  rw [uavg_add,uavg_add,uavg_const,uavg_div,uavg_mul,uavg_add,avg_mark,uavg_const] at hkp
  have heq : uavg T = uavg K := uavg_prod T
  rw [heq, uavg_prod K] at hm
  rw [uavg_prod (f := fun i => K i ^ 2)] at ht2
  have fb : 0 ≤ frac bad := by unfold frac; positivity
  have hl' : 1/3000 ≤ frac good := by linarith only [hl,hm,ht2,hkp,fb]
  have ha : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hc : (Fintype.card A : ℝ) ≤ 3000 * good.card := by linarith only [(le_div_iff₀ ha).mp hl']
  exact_mod_cast hc

end
end GP.Nonlinear
