import NL.CubicPairs

/-! # The positive pairing contribution to the fourth moment -/
namespace GP.Nonlinear.Rows
open Finset
noncomputable section
variable {n p : ℕ}

lemma two_equal_sum {x : Tuple n p 2} (hv : Valid x) (f : CPoint n p → ZMod 2) :
    ∑ i, f (x i) = 0 := by
  rw [Fin.sum_univ_two, valid_two hv]
  exact (show ∀ t : ZMod 2, t+t=0 by decide) _

def pairedFour (n p : ℕ) := survivors n p 4 \ sparse n p 4

lemma pairedFour_sum {x : Tuple n p 4} (hv : x ∈ pairedFour n p)
    (f : CPoint n p → ZMod 2) : ∑ i, f (x i) = 0 := by
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hv
  have h := (mem_survivors _).mp hm
  obtain ⟨i,j,hij⟩ := some_pair (x := x) (fun hin => hn ((mem_sparse x).mpr ⟨h,hin⟩))
  rw [rest_sum hij (show ∀ t : ZMod 2, t+t=0 by decide)]
  exact two_equal_sum ((rest_valid hij).mp h) f

def four (j : Fin 3) (v w : CPoint n p) : Tuple n p 4 :=
  rebuild 0 j v (fun _ : Fin 2 => w)

lemma four_mem (j : Fin 3) (v w : CPoint n p) : four j v w ∈ pairedFour n p := by
  have h : Valid (fun _ : Fin 2 => w) := by
    constructor
    · rw [Fin.sum_univ_two]; exact point_two _
    · intro t; rw [Fin.sum_univ_two]
      exact (show ∀ z : ZMod 2, z+z=0 by decide) _
  have hj : Paired (four j v w) 0 j := rebuild_paired _ _ _ _
  have hm : Valid (four j v w) := by
    apply (rest_valid hj).mpr
    rw [four, rest_rebuild]
    exact h
  exact mem_sdiff.mpr ⟨(mem_survivors _).mpr hm, fun hn =>
    Fin.ne_succAbove 0 j (((mem_sparse _).mp hn).2 hj)⟩

lemma four_zero (j : Fin 3) (v w : CPoint n p) : four j v w 0 = v := by
  simp only [four, rebuild, Fin.insertNth_apply_same]

lemma four_succ (j : Fin 3) (v w : CPoint n p) (i : Fin 3) :
    four j v w ((0 : Fin 4).succAbove i) = if i=j then v else w := by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl|⟨a,rfl⟩
  · simp only [four,rebuild,Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, if_true]
  · simp only [four,rebuild,Fin.insertNth_apply_succAbove, if_neg (Fin.succAbove_ne _ _)]

lemma four_inj (j k : Fin 3) (v w a b : CPoint n p)
    (_h : v ≠ w) (h' : a ≠ b) (he : four j v w = four k a b) :
    (j,v,w) = (k,a,b) := by
  have h0 := congrFun he 0
  rw [four_zero, four_zero] at h0
  subst a
  have h1 := congrFun he ((0 : Fin 4).succAbove j)
  rw [four_succ, four_succ, if_pos rfl] at h1
  by_cases e : j = k
  · subst k
    have h2 := congrFun he ((0 : Fin 4).succAbove (j.succAbove 0))
    rw [four_succ, four_succ, if_neg (Fin.succAbove_ne _ _),
      if_neg (Fin.succAbove_ne _ _)] at h2
    rw [h2]
  · rw [if_neg e] at h1
    exact False.elim (h' h1)

lemma paired_lower (n p : ℕ) :
    3 * Fintype.card (CPoint n p)^2 ≤ (pairedFour n p).card + 3*Fintype.card (CPoint n p) := by
  classical
  let enc : Fin 3 × CPoint n p × CPoint n p →
      ↥(pairedFour n p) ⊕ (Fin 3 × CPoint n p) := fun d =>
    if d.2.1 = d.2.2 then Sum.inr (d.1,d.2.1)
    else Sum.inl ⟨four d.1 d.2.1 d.2.2, four_mem _ _ _⟩
  have hi : Function.Injective enc := by
    rintro ⟨j,v,w⟩ ⟨k,a,b⟩ he
    dsimp only [enc] at he
    split at he <;> split at he
    · rename_i hw hb
      subst w
      subst b
      exact congrArg (fun d : Fin 3 × CPoint n p => (d.1,d.2,d.2)) (Sum.inr.inj he)
    · contradiction
    · contradiction
    · rename_i hw hb
      exact four_inj j k v w a b hw hb (congrArg Subtype.val (Sum.inl.inj he))
  have hc := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, @Fintype.card_prod (Fin 3) (CPoint n p) _ _,
    Fintype.card_coe, Fintype.card_fin] at hc
  rw [sq]
  exact hc

end
end GP.Nonlinear.Rows
