import NL.Cubic

/-!
# Polarization in the split cubic model

Applying two coordinate differences to a cubic monomial leaves either zero or a
single factor. On the main subspace this factor is zero if it is a control.
A third difference therefore gives precisely a directional slice of the
main cubic tensor. Subtracting two phases first eliminates all public terms.
-/

namespace GP.Nonlinear

variable {n p : ℕ}

def phaseDiff (f : CDir n → ZMod 2) (a x : CDir n) : ZMod 2 := f (x + a) - f x

def polarBit (f : CDir n → ZMod 2) (a : CDir n) (j k : Fin n) : ZMod 2 :=
  phaseDiff (phaseDiff (phaseDiff f (Pi.single j 1)) (Pi.single k 1)) a 0

theorem polarBit_as_polar (f : CDir n → ZMod 2) (a : CDir n) (j k : Fin n) :
    polarBit f a j k =
      phaseDiff f a (Pi.single j 1 + Pi.single k 1) -
      phaseDiff f a (Pi.single j 1) - phaseDiff f a (Pi.single k 1) +
      phaseDiff f a 0 := by
  simp only [polarBit, phaseDiff, zero_add]
  rw [show a + Pi.single k 1 + Pi.single j 1 = Pi.single j 1 + Pi.single k 1 + a by
        ac_rfl,
      show (Pi.single k (1 : ZMod 2) : CDir n) + Pi.single j 1 =
        Pi.single j 1 + Pi.single k 1 by ac_rfl,
      add_comm a (Pi.single k 1), add_comm a (Pi.single j 1)]
  ring

namespace SplitPolar

def mono (s : Finset (CSite n p)) (x : CDir n) : ZMod 2 :=
  ∏ i ∈ s, cCoord ((x,0),0) i

lemma coord_add_single (x : CDir n) (j : Fin n) (i : CSite n p)
    (hne : i ≠ Sum.inl j) :
    cCoord ((x + Pi.single j 1, 0), 0) i = cCoord ((x,0),0) i := by
  rcases i with i|i
  · have h : i ≠ j := fun h => hne (congrArg Sum.inl h)
    change (x + Pi.single j 1 : CDir n) i = x i
    simp [Pi.single_apply, h, Ne.symm h]
  · rfl

lemma diff_mono (s : Finset (CSite n p)) (j : Fin n) :
    phaseDiff (mono s) (Pi.single j 1) =
      if Sum.inl j ∈ s then mono (s.erase (Sum.inl j)) else 0 := by
  funext x
  unfold phaseDiff
  split
  next h =>
    have he : mono (s.erase (Sum.inl j)) (x + Pi.single j 1) =
        mono (s.erase (Sum.inl j)) x :=
      Finset.prod_congr rfl fun i hi => coord_add_single x j i (Finset.mem_erase.mp hi).1
    have hm (w : CDir n) : mono s w = w j * mono (s.erase (Sum.inl j)) w :=
      (Finset.mul_prod_erase s (fun i => cCoord ((w,0),0) i) h).symm
    rw [hm, hm, he]
    simp [add_mul]
  next h =>
    have he : mono s (x + Pi.single j 1) = mono s x := by
      apply Finset.prod_congr rfl
      intro i hi
      exact coord_add_single x j i (by rintro rfl; exact h hi)
    rw [he, sub_self]
    rfl

lemma triple_test {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3)
    (i j k : α) :
    s = {i,j,k} ↔ j ∈ s ∧ k ∈ s.erase j ∧ i ∈ (s.erase j).erase k := by
  constructor
  · rintro rfl
    have hij : i ≠ j := by
      rintro rfl
      rw [Finset.insert_idem] at hs
      exact (by decide : ¬ 3 ≤ 2) (hs ▸ Finset.card_le_two)
    have hik : i ≠ k := by
      rintro rfl
      rw [Finset.insert_comm, show ({j,i,i} : Finset α) = {j,i} by ext; simp] at hs
      exact (by decide : ¬ 3 ≤ 2) (hs ▸ Finset.card_le_two)
    have hjk : j ≠ k := by
      rintro rfl
      rw [show ({i,j,j} : Finset α) = {i,j} by ext; simp] at hs
      exact (by decide : ¬ 3 ≤ 2) (hs ▸ Finset.card_le_two)
    simp [Finset.mem_erase, hij, hik, hjk, Ne.symm hjk]
  · rintro ⟨hj,hk,hi⟩
    have hcard : ((s.erase j).erase k).card = 1 := by
      rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hj, hs]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    rw [hu, Finset.mem_singleton] at hi
    subst u
    calc
      s = insert j (s.erase j) := (Finset.insert_erase hj).symm
      _ = insert j (insert k ((s.erase j).erase k)) := by rw [Finset.insert_erase hk]
      _ = _ := by
        rw [hu]
        ext
        simp [or_assoc, or_left_comm, or_comm]


lemma polar_mono (t : CTrip n p) (a : CDir n) (j k : Fin n) :
    polarBit (mono t.val) a j k =
      ∑ i : Fin n, if t.val = {Sum.inl i, Sum.inl j, Sum.inl k} then a i else 0 := by
  have hc := (Finset.mem_powersetCard.mp t.property).2
  change t.val.card = 3 at hc
  simp_rw [triple_test hc]
  unfold polarBit
  rw [diff_mono]
  split
  next hj =>
    rw [diff_mono]
    split
    next hk =>
      have herase : ((t.val.erase (Sum.inl j)).erase (Sum.inl k)).card = 1 := by
        rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hj, hc]
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp herase
      rw [hi]
      rcases i with i | (i|i)
      · simp [phaseDiff, mono, hj, hk, hi, cCoord]
      · simp [phaseDiff, mono, hj, hk, hi, cCoord]
      · simp [phaseDiff, mono, hj, hk, hi, cCoord]
    next hk => simp [phaseDiff, hk]
  next hj => simp [phaseDiff, hj]

lemma lookup_sum (X : CInput n p) (i j k : Fin n) (w : ZMod 2) :
    (∑ t : CTrip n p, X t *
      (if t.val = {Sum.inl i, Sum.inl j, Sum.inl k} then w else 0)) =
      w * cEntry X {Sum.inl i, Sum.inl j, Sum.inl k} := by
  let s : Finset (CSite n p) := {Sum.inl i, Sum.inl j, Sum.inl k}
  by_cases h : s ∈ (Finset.univ : Finset (CSite n p)).powersetCard 3
  · rw [Finset.sum_eq_single_of_mem (⟨s,h⟩ : CTrip n p) (Finset.mem_univ _)]
    · rw [if_pos rfl, mul_comm]
      exact congrArg (fun z => w * z) (cEntry_val X ⟨s,h⟩).symm
    · intro t _ ht
      rw [if_neg (show t.val ≠ s from fun e => ht (Subtype.ext e)), mul_zero]
  · rw [cEntry, dif_neg h, mul_zero]
    exact Finset.sum_eq_zero fun t _ => by
      have he : t.val ≠ s := fun e => h (e ▸ t.property)
      rw [if_neg he, mul_zero]

lemma polar_sum (X : CInput n p) (a : CDir n) (j k : Fin n) :
    polarBit (fun x => ∑ t : CTrip n p, X t * mono t.val x) a j k =
       cubicTensor X a j k := by
  calc
    _ = ∑ t : CTrip n p, X t * polarBit (mono t.val) a j k := by
      simp only [polarBit, phaseDiff, mul_sub, Finset.sum_sub_distrib]
    _ = _ := by
      simp_rw [polar_mono, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      exact fun i _ => lookup_sum X i j k (a i)

end SplitPolar

open SplitPolar in
theorem polar_cubicPhase (b : CPoint n p → ZMod 2) (X Y : CInput n p)
    (a : CDir n) (j k : Fin n) :
    polarBit (fun x => cubicPhase b X ((x,0),0) - cubicPhase b Y ((x,0),0)) a j k =
      ((cubicTensor X - cubicTensor Y) a) j k := by
  simp only [LinearMap.sub_apply, Matrix.sub_apply, ← polar_sum, cubicPhase,
    add_sub_add_left_eq_sub, polarBit, phaseDiff, mono]
  ring

end GP.Nonlinear
