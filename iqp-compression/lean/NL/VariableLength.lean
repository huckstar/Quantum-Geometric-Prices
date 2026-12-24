import NL.Price

/-!
# Expected length for arbitrary binary words

No prefix condition is used in the lower bound. A short word has an
injective numerical representation with a leading sentinel bit. Counting
short descriptions on the scored set leaves a positive fraction of long
ones.
-/
namespace GP.Nonlinear.VariableLength
open Finset
open scoped Classical
noncomputable section

def index : List Bool → ℕ
  | [] => 1
  | false :: w => 2 * index w
  | true :: w => 2 * index w + 1

lemma index_pos (w : List Bool) : 0 < index w := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [index] <;> omega

lemma index_lt (w : List Bool) : index w < 2 ^ (w.length + 1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons, pow_succ]
    cases b <;> simp only [index] <;> omega

lemma index_injective : Function.Injective index := by
  intro v w
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => simp
    | cons b w =>
      have h := index_pos w
      cases b <;> simp only [index] <;> omega
  | cons b v ih =>
    cases w with
    | nil =>
      have h := index_pos v
      cases b <;> simp only [index] <;> omega
    | cons c w =>
      cases b <;> cases c <;> simp only [index] <;> intro h <;> try omega
      all_goals exact congrArg (List.cons _) (ih (by omega))

def pack (t : ℕ) (w : List Bool) : Fin (2^t) :=
  ⟨index w % 2^t, Nat.mod_lt _ (by positivity)⟩

lemma pack_inj {t : ℕ} {v w : List Bool} (hv : v.length < t) (hw : w.length < t)
    (h : pack t v = pack t w) : v = w := by
  have e := congrArg Fin.val h
  change index v % 2^t = index w % 2^t at e
  rw [Nat.mod_eq_of_lt ((index_lt v).trans_le (Nat.pow_le_pow_right (by decide) hv)),
      Nat.mod_eq_of_lt ((index_lt w).trans_le (Nat.pow_le_pow_right (by decide) hw))] at e
  exact index_injective e

variable {X : Type*} [Fintype X] [Nonempty X] {N H : ℕ}

theorem mean_from_count (encode : X → List Bool)
    (hx : Fintype.card X = 2^N) (L : Finset X) (hl : Fintype.card X ≤ 100 * L.card)
    (hs : ∀ t, (L.filter (fun x => (encode x).length < t)).card ≤ 2^(t+H)) :
    (N : ℝ) ≤ 200 * uavg (fun x => ((encode x).length : ℝ)) + H + 8 := by
  by_cases hN : N ≤ H+8
  · have hn : 0 ≤ uavg (fun x => ((encode x).length : ℝ)) := by unfold uavg; positivity
    have h : (N:ℝ) ≤ H+8 := by exact_mod_cast hN
    linarith only [hn,h]
  let t := N-(H+8)
  let S := L.filter (fun x => (encode x).length < t)
  have ht : t+H+8=N := by omega
  have hsmall : 256*S.card ≤ Fintype.card X := by
    rw [hx, ← ht, pow_add]
    exact (Nat.mul_le_mul_left _ (hs t)).trans_eq (by rw [mul_comm]; rfl)
  have hc := card_sdiff_add_card_eq_card (show S ⊆ L from filter_subset _ _)
  have hlong : Fintype.card X ≤ 200*(L \ S).card := by omega
  have hlong' : (Fintype.card X : ℝ) ≤ 200*(L \ S).card := by exact_mod_cast hlong
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hsum : (t:ℝ) * Fintype.card X ≤ 200 * ∑ x, ((encode x).length : ℝ) := by
    calc
      _ ≤ t * (200 * ((L \ S).card : ℝ)) := mul_le_mul_of_nonneg_left hlong' (by positivity)
      _ = 200 * ∑ _x ∈ L \ S, (t:ℝ) := by simp; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (L \ S))
          (fun _ _ _ => by positivity))
        apply sum_le_sum
        intro x hx'
        obtain ⟨hxL,hxS⟩ := mem_sdiff.mp hx'
        have : t ≤ (encode x).length := le_of_not_gt (fun h => hxS (mem_filter.mpr ⟨hxL,h⟩))
        exact_mod_cast this
  have he : (t:ℝ)+H+8=N := by exact_mod_cast ht
  unfold uavg
  rw [← mul_div_assoc]
  linarith only [he,(le_div_iff₀ hp).mpr hsum]


variable {n p : ℕ}

/-- The variable-length counterpart of `finite_price`, with the same
hypotheses on the ensemble. -/
theorem finite_mean_price (b : Public n p) (bad : BadMask n p)
    (hm : ∀ x y, cubicSide x = cubicSide y → bad x = bad y)
    (h2 : 2999/1000 ≤ uavg (fun x => uavg (fun i => law b x i ^ 2)))
    (h3 : uavg (fun x => uavg (fun i => law b x i ^ 3)) ≤ 1501/100)
    (h4 : uavg (fun x => uavg (fun h => offDeriv (cubicPhase b x) h ^ 4)) ≤ 60)
    (hb : uavg (fun x => frac (bad x)) ≤ 1/100000)
    (G : Finset (CInput n p)) (hg : 99 * Fintype.card (CInput n p) ≤ 100 * G.card)
    (hp : ∀ x ∈ G, ProbeOK b bad x)
    (encode : CInput n p → List Bool) (Q : List Bool → CPoint n p → ℝ)
    (he : uavg (fun x => densityTV (law b x) (Q (encode x))) ≤ 1/10) :
    (((n+2*p).choose 3 : ℕ) : ℝ) ≤ 200 * uavg (fun x => ((encode x).length : ℝ)) +
      ((2*p*(n+2*p)^2 + (n^2+200*p*n^2+12*n+12*n^2) : ℕ) : ℝ) + 8 := by
  let L := G.filter fun x => 27/25 ≤ phaseScore b bad x (Q (encode x))
  have hL : Fintype.card (CInput n p) ≤ 100 * L.card :=
    score_large (law b) (Q ∘ encode) (fun x => offDeriv (cubicPhase b x)) bad
      (fun _ => cubicWalsh_nonneg _) (fun _ => cubicWalsh_normalized _) h2 h3 h4 hb he G hg
  apply mean_from_count encode (card_cInput n p) L hL
  intro t
  let S := L.filter (fun x => (encode x).length < t)
  let d := n^2+200*p*n^2+12*n+12*n^2
  have hs : S.card ≤ Fintype.card (Fin (2^t) × CSide n p) * 2^d := by
    refine count_by_message S (fun x => (pack t (encode x),cubicSide x)) ?_
    intro A hA hcoll
    apply tensor_list_bound A cubicTensor
    · exact fun x hx y hy et => cubic_injective (congrArg Prod.snd (hcoll x hx y hy)) et
    · intro x hx y hy
      obtain ⟨hxL,hxt⟩ := mem_filter.mp (hA hx)
      obtain ⟨hyL,hyt⟩ := mem_filter.mp (hA hy)
      obtain ⟨hxg,hxe⟩ := mem_filter.mp hxL
      obtain ⟨_,hye⟩ := mem_filter.mp hyL
      have hs' : cubicSide x = cubicSide y := congrArg Prod.snd (hcoll x hx y hy)
      have hc := pack_inj hxt hyt (congrArg Prod.fst (hcoll x hx y hy))
      rw [hc] at hxe
      exact many_slices b bad x y _ hs' (hm _ _ hs') hxe hye (hp _ hxg)
  rw [Fintype.card_prod, Fintype.card_fin, card_cSide, ← pow_add, ← pow_add, add_assoc] at hs
  exact hs

end
end GP.Nonlinear.VariableLength
