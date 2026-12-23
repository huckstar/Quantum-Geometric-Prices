import NL.BlockConditions
import NL.Amplify

/-! The full directed mask representation projects uniformly to an arbitrary
rectangular block of the polar matrix with disjoint row and column indices. -/
namespace GP.Nonlinear
open Module LinearMap Finset
open scoped Classical
noncomputable section
local notation "k" => ZMod 2

variable {n p b : ℕ}

theorem quadVal_hasPolar (a : Offset n) :
    HasPolar (quadVal a) (fun i r => a (r,i) + a (i,r)) := by
  intro x y
  unfold quadVal
  simp only [Fintype.sum_prod_type, Pi.add_apply, Pi.zero_apply, mul_zero, sum_const_zero,
    add_zero, ← sum_sub_distrib]
  simp only [add_mul,sum_add_distrib]
  rw [sum_comm (f:=fun i r => a (r,i) * x r * y i)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  ring

theorem offDiag_hasPolar (a : Offset n) :
    HasPolar (quadVal (offDiag a)) (fun i r => a (r,i) + a (i,r)) := by
  have he : (fun i r => offDiag a (r,i) + offDiag a (i,r)) =
      (fun i r => a (r,i) + a (i,r)) := by
    funext i r
    by_cases h : i = r
    · subst r
      simp [offDiag,show ∀ t : k, t+t=0 by decide]
    · simp [offDiag,h,Ne.symm h]
  rw [← he]
  exact quadVal_hasPolar _

def drawCore (d : Amplify.Draw p (Offset n)) : Core n p :=
  fun j => quadVal (offDiag (d (Pi.single j 1)))

def coreMatrix (d : Amplify.Draw p (Offset n)) : Draw k (Fin p) (Fin n) :=
  fun i t => d (Pi.single t.1 1) (t.2,i) + d (Pi.single t.1 1) (i,t.2)

theorem drawCore_polar (d : Amplify.Draw p (Offset n)) :
    CorePolar (drawCore d) (coreMatrix d) :=
  fun j => offDiag_hasPolar (d (Pi.single j 1))

namespace BlockDraw
def row (hn : 2*b ≤ n) (i : Fin b) : Fin n := ⟨i.val, by omega⟩
def col (hn : 2*b ≤ n) (i : Fin b) : Fin n := ⟨b+i.val, by omega⟩

def cross (hn : 2*b ≤ n) : Amplify.Draw p (Offset n) →ₗ[k] Draw k (Fin p) (Fin b) where
  toFun d := drawRestrict (row hn) (col hn) (coreMatrix d)
  map_add' := by
    intro x y
    funext i t
    simp only [drawRestrict,coreMatrix,LinearMap.add_apply,Pi.add_apply]
    exact add_add_add_comm _ _ _ _
  map_smul' := by
    intro c x
    funext i t
    simp only [drawRestrict,coreMatrix,LinearMap.smul_apply,Pi.smul_apply,
      RingHom.id_apply,smul_add]

theorem cross_surjective (hn : 2*b ≤ n) : Function.Surjective (cross (p:=p) hn) := by
  intro R
  let g : Fin p → Offset n := fun j x =>
    if h : x.1.val < b ∧ b ≤ x.2.val ∧ x.2.val < 2*b then
      R ⟨x.1.val,h.1⟩ (j,⟨x.2.val-b, by omega⟩) else 0
  let d : Amplify.Draw p (Offset n) := Fintype.linearCombination k g
  have hd (j : Fin p) : d (Pi.single j 1) = g j := by
    simp only [d,Fintype.linearCombination_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_apply,h,Ne.symm h]
    · simp
  have eq1 (j : Fin p) (i r : Fin b) : g j (col hn r, row hn i) = 0 := by
    dsimp only [g,col,row]
    rw [dif_neg (by omega)]
  have eq2 (j : Fin p) (i r : Fin b) : g j (row hn i, col hn r) = R i (j,r) := by
    dsimp only [g,col,row]
    rw [dif_pos (by omega)]
    simp
  refine ⟨d,?_⟩
  funext i t
  change coreMatrix d (row hn i) (t.1,col hn t.2) = _
  simp only [coreMatrix,hd,eq1,eq2,zero_add]

/-- A surjective linear projection has uniform fibers. -/
theorem pullback {U V : Type*} [AddCommGroup U] [Module k U] [Finite U]
    [AddCommGroup V] [Module k V] [Finite V] (f : U →ₗ[k] V)
    (hf : Function.Surjective f) (P : V → Prop) :
    Nat.card {x : U // P (f x)} * Nat.card V ≤ Nat.card {y : V // P y} * Nat.card U := by
  choose g hg using hf
  let lift : {x : U // P (f x)} × V → {y : V // P y} × U :=
    fun a => (⟨f a.1.val,a.1.property⟩,a.1.val + g a.2)
  have hi : Function.Injective lift := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    have h1 : f x.val = f x'.val := congrArg Subtype.val (congrArg Prod.fst h)
    have h2 : x.val + g y = x'.val + g y' := congrArg Prod.snd h
    have h3 := congrArg f h2
    rw [map_add,map_add,hg,hg,h1] at h3
    have e := add_left_cancel h3
    subst y'
    exact Prod.ext (Subtype.ext (add_right_cancel h2)) rfl
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective lift hi

end BlockDraw
end
end GP.Nonlinear
