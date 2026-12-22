import GeometricPriceLean.IQPSingle
import GeometricPriceLean.IQPFiberSupport

/-! A face of labels permits exactly the coordinates of the omitted block to vary.
Both the sum and squared norm of the amplitudes on a face survive a completion
of the omitted coefficients. -/
noncomputable section
namespace GP.Face
open GP.Cubic GP.Paths GP.Adaptive GP.Single Finset
open scoped Classical BigOperators
variable {m : ℕ}

def face (J : Finset (Fin m)) (y : Site m) : Finset (Site m) :=
  univ.filter (fun z => ∀ i ∉ J, z i = y i)

theorem mem_face {J : Finset (Fin m)} {y z : Site m} :
    z ∈ face J y ↔ ∀ i ∉ J, z i = y i := by simp [face]

theorem self_mem (J : Finset (Fin m)) (y : Site m) : y ∈ face J y :=
  mem_face.mpr fun _ _ => rfl

theorem card_face (J : Finset (Fin m)) (y : Site m) :
    (face J y).card = 2 ^ J.card := by
  let w (f : J → Bit) : Site m := fun i => if h : i ∈ J then f ⟨i,h⟩ else y i
  rw [← FiberRows.assignment_card J, ← card_univ]
  symm
  apply card_bij (fun f _ => w f)
  · exact fun _ _ => mem_face.mpr (fun i hi => dif_neg hi)
  · intro f _ g _ h
    ext i
    simpa only [w,dif_pos i.property] using congrFun h i.val
  · intro z hz
    refine ⟨fun i => z i.val,mem_univ _,?_⟩
    funext i
    by_cases h : i ∈ J
    · exact dif_pos h
    · exact (dif_neg h).trans (mem_face.mp hz i h).symm

theorem inter (J K : Finset (Fin m)) (y : Site m) :
    face J y ∩ face K y = face (J ∩ K) y := by
  ext z
  simp only [mem_inter, mem_face]
  constructor
  · rintro ⟨h,g⟩ i hi
    by_cases hj : i ∈ J
    · exact g i fun hk => hi ⟨hj,hk⟩
    · exact h i hj
  · exact fun h => ⟨fun i hi => h i (fun a => hi a.1),fun i hi => h i (fun a => hi a.2)⟩

theorem same (J : Finset (Fin m)) (y z : Site m) (h : z ∈ face J y) :
    face J z = face J y := by
  ext w
  simp only [mem_face]
  exact ⟨fun h' i hi => (h' i hi).trans (mem_face.mp h i hi),
    fun h' i hi => (h' i hi).trans (mem_face.mp h i hi).symm⟩

theorem separate (J : Finset (Fin m)) (y z : Site m) (h : z ∉ face J y) :
    Disjoint (face J y) (face J z) := by
  apply disjoint_left.mpr
  intro w hw hz
  exact h (mem_face.mpr fun i hi => (mem_face.mp hz i hi).symm.trans (mem_face.mp hw i hi))

theorem cancel (J : Finset (Fin m)) (y x : Site m) (i : Fin m) (hi : i ∈ J) (hx : x i ≠ 0) :
    ∑ z ∈ face J y, paritySign (row x z) = 0 := by
  let a : Site m := Pi.single i 1
  have ha : row x a ≠ 0 := by rwa [show a = Pi.single i 1 from rfl, row_single]
  have eq : (∑ z ∈ face J y, paritySign (row x (z+a))) =
      ∑ z ∈ face J y, paritySign (row x z) := by
    apply sum_bij' (fun z _ => z+a) (fun z _ => z-a)
    · intro z hz
      exact mem_face.mpr fun j hj => by
        simp [a,Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact hj hi),mem_face.mp hz j hj]
    · intro z hz
      exact mem_face.mpr fun j hj => by
        simp [a,Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact hj hi),mem_face.mp hz j hj]
    · exact fun _ _ => add_sub_cancel_right _ _
    · exact fun _ _ => sub_add_cancel _ _
    · exact fun _ _ => rfl
  simp only [map_add, paritySign_flip _ _ ha, sum_neg_distrib] at eq
  linarith only [eq]

def known (J : Finset (Fin m)) : Finset (Triple m) :=
  univ.filter (fun e => ¬ e.val ⊆ J)

def complete (J : Finset (Fin m)) (X : Tape m) : Tape m :=
  fun e => if e ∈ known J then X e else 0

theorem sign_eq (J : Finset (Fin m)) (X : Tape m) (x t : Site m)
    (h : ∀ i ∈ J, x i = t i) :
    row (cube x + cube t) (complete J X) = row (cube x + cube t) X := by
  simp only [row_eval, Pi.add_apply]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e.val ⊆ J
  · have heq : cube x e = cube t e := prod_congr rfl (fun i hi => h i (he hi))
    rw [heq,← two_mul,show (2:Bit) = 0 by decide,zero_mul,zero_mul,zero_mul]
  · simp [complete,known,he]

theorem crossed (a : Site m → Bit) (J : Finset (Fin m)) (X : Tape m)
    (y x t : Site m) :
    (∑ z ∈ face J y,
      (vec a z x * paritySign (row (cube x) (complete J X))) *
      (vec a z t * paritySign (row (cube t) (complete J X)))) =
    ∑ z ∈ face J y, (vec a z x * paritySign (row (cube x) X)) *
      (vec a z t * paritySign (row (cube t) X)) := by
  let c (d : Tape m) := paritySign (a x) * paritySign (a t) *
    paritySign (row (cube x + cube t) d) / (Real.sqrt (Fintype.card (Site m)))^2
  have eq (z : Site m) (d : Tape m) :
      (vec a z x * paritySign (row (cube x) d)) *
      (vec a z t * paritySign (row (cube t) d)) =
        paritySign (row (x+t) z) * c d := by
    simp only [c,vec,walsh,row_add,LinearMap.add_apply,sign_add]
    ring
  simp_rw [eq,← sum_mul]
  by_cases h : ∀ i ∈ J, x i = t i
  · unfold c
    rw [sign_eq J X x t h]
  · push_neg at h
    obtain ⟨i,hi,hne⟩ := h
    have hn : (x+t) i ≠ 0 := by
      intro hz
      have ht : t i + t i = 0 := by rw [← two_mul,show (2:Bit) = 0 by decide,zero_mul]
      exact hne (add_right_cancel (hz.trans ht.symm))
    rw [cancel J y (x+t) i hi hn,zero_mul,zero_mul]

theorem squares (a : Site m → Bit) (J : Finset (Fin m)) (X : Tape m) (y : Site m) :
    (∑ z ∈ face J y, (amp a (complete J X) z)^2) = ∑ z ∈ face J y, (amp a X z)^2 := by
  simp only [amp,Moments.sumPhase,sq,sum_mul_sum]
  rw [sum_comm, sum_comm (s := face J y)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,sum_comm (s := face J y)]
  exact sum_congr rfl fun t _ => crossed a J X y x t

theorem first (a : Site m → Bit) (J : Finset (Fin m)) (X : Tape m) (y : Site m) :
    (∑ z ∈ face J y, amp a (complete J X) z) = ∑ z ∈ face J y, amp a X z := by
  simp only [amp,Moments.sumPhase]
  rw [sum_comm,sum_comm (s := face J y)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i ∈ J, x i = 0
  · have hz : cube (0 : Site m) = 0 := by
      funext e
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < e.val.card by rw [e.property]; decide)
      exact prod_eq_zero hj rfl
    have hs := sign_eq J X x 0 h
    rw [hz,add_zero] at hs
    rw [hs]
  · push_neg at h
    obtain ⟨i,hi,hx⟩ := h
    simp only [vec,walsh,← sum_mul,← sum_div,cancel J y x i hi hx,zero_div,zero_mul]

end GP.Face
