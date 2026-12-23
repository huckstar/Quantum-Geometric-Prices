import NL.BlockGood
import NL.SpectralGauss

/-! The restricted phase has the block polar matrix analyzed by the rank lemma. -/
namespace GP.Nonlinear
open Module LinearMap Finset
open scoped Classical
noncomputable section
local notation "k" => ZMod 2

section
variable {T V : Type*} [Fintype T] [AddCommGroup V] [Module k V]

def stackDual : (T → V →ₗ[k] k) →ₗ[k] ((T → V) →ₗ[k] k) where
  toFun L := ∑ i, (L i).comp (LinearMap.proj i)
  map_add' := by
    intro L M
    apply LinearMap.ext
    intro v
    simp [LinearMap.sum_apply,sum_add_distrib]
  map_smul' := by
    intro c L
    apply LinearMap.ext
    intro v
    simp [LinearMap.sum_apply,mul_sum]

theorem stack_apply (L : T → V →ₗ[k] k) (X : T → V) : stackDual L X = ∑ i, L i (X i) := by
  change (∑ i, (L i).comp (LinearMap.proj i)) X = _
  simp [LinearMap.sum_apply]

theorem stack_inj : Function.Injective (stackDual (T := T) (V := V)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro L hL
  funext i
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun hL (Pi.single i x)
  rw [stack_apply, Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj
    simp [Pi.single_apply,hj,Ne.symm hj]
  · simp

theorem rank_stack [FiniteDimensional k V] (B : (T → V) →ₗ[k] (T → V →ₗ[k] k)) :
    finrank k (range (stackDual.comp B)) = finrank k (range B) := by
  have h : LinearMap.ker (stackDual.comp B) = LinearMap.ker B := by
    ext X
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    exact ⟨fun h => stack_inj (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩
  have he := (stackDual.comp B).finrank_range_add_finrank_ker
  rw [h] at he
  exact Nat.add_right_cancel (he.trans B.finrank_range_add_finrank_ker.symm)
end

variable {n s p : ℕ}

def slotCov (V : Submodule k (Slot s → k)) (b : Bool) (i : Fin s) : V →ₗ[k] k :=
  (LinearMap.proj (φ := fun _ : Slot s => k) (i,b)).domRestrict V

theorem slot_pairs (V : Submodule k (Slot s → k)) :
    Function.Injective (fun x => (fun i => slotCov V false i x, fun i => slotCov V true i x)) := by
  intro x y h
  apply Subtype.ext
  funext t
  rcases t with ⟨i,b⟩
  cases b
  · exact congrFun (congrArg Prod.fst h) i
  · exact congrFun (congrArg Prod.snd h) i

def slotVec {V : Submodule k (Slot s → k)} (t : Slot s) : (Fin n → V) →ₗ[k] CDir n :=
  LinearMap.pi fun i => (slotCov V t.2 t.1).comp (LinearMap.proj i)

variable {M : Core n p} {A : Draw k (Fin p) (Fin n)} {P : PairQ n}
    {D E : Fin n → Fin n → k}

/-- Formula on a single slot. -/
private theorem pair_polar (hM : CorePolar M A) (hP : PairPolar P E D)
    (u : CDir p) (b : Bool) (x y : CDir n) :
    pairPhase M P u b (x+y) - pairPhase M P u b x - pairPhase M P u b y +
        pairPhase M P u b 0 =
    ∑ i, ∑ r, (E i r * (x r * y i) + (if b then D i r * (x r * y i) else 0) +
        ∑ j, A i (j,r) * (u j * (x r * y i))) := by
  have hp : P b (x+y) - P b x - P b y + P b 0 =
      ∑ i, ∑ r, (E i r * (x r * y i) + (if b then D i r * (x r * y i) else 0)) := by
    cases b
    · simpa only [Bool.false_eq_true, if_false,add_zero,mul_assoc] using hP.1 x y
    · simpa only [if_true, Pi.add_apply,add_mul,mul_assoc] using hP.2 x y
  have hm : (∑ j, u j * M j (x+y)) - (∑ j, u j * M j x) - (∑ j, u j * M j y) +
      (∑ j, u j * M j 0) = ∑ i, ∑ r, ∑ j, A i (j,r) * (u j * (x r * y i)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    simp only [← mul_sub, ← mul_add, hM _ x y, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro j _
    ring
  unfold pairPhase
  rw [add_sub_add_comm,add_sub_add_comm,add_add_add_comm,hp,hm]
  simp only [sum_add_distrib]


variable {V : Submodule k (Slot s → k)}

private theorem slot_polar (hV : Isotropic V) (u : Fin s → CDir p) (i r : Fin n) (x y : V) :
    (∑ t : Slot s, (E i r * (x.val t * y.val t) +
        (if t.2 then D i r * (x.val t * y.val t) else 0) +
        ∑ j, A i (j,r) * (u t.1 j * (x.val t * y.val t)))) =
      (∑ j, A i (j,r) *
        slotForms (slotCov V false) (slotCov V true) u j x y) +
        D i r * commonSlot (slotCov V true) x y := by
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hV _ x.property _ y.property,
      mul_zero, zero_add, add_comm]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    congr 1
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,slotForms,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,squareForm,smulRight_apply]
    apply sum_congr rfl
    intro a _
    rw [← mul_add, add_comm (x.val (a,true) * _)]
    rfl
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, if_false,
      if_true, add_zero, ← mul_sum, commonSlot, LinearMap.sum_apply, squareForm,
      smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
    rfl

def restrictedPhase (M : Core n p) (P : PairQ n) (u : Fin s → CDir p) (X : Fin n → V) : k :=
  rowPhase M P u (fun i => (X i).val)

def polarBlock (V : Submodule k (Slot s → k)) (u : Fin s → CDir p)
    (A : Draw k (Fin p) (Fin n)) (D : Fin n → Fin n → k) :=
  fullBlock (slotForms (slotCov V false) (slotCov V true) u) (commonSlot (slotCov V true)) A D

theorem restrictedPhase_polar (hM : CorePolar M A) (hP : PairPolar P E D)
    (hV : Isotropic V) (u : Fin s → CDir p) (X Y : Fin n → V) :
    restrictedPhase M P u (X+Y) - restrictedPhase M P u X -
      restrictedPhase M P u Y + restrictedPhase M P u (0 : Fin n → V) =
    stackDual (polarBlock V u A D X) Y := by
  let q (Z : Fin n → V) (t : Slot s) := pairPhase M P (u t.1) t.2 (slotVec (V := V) t Z)
  change (∑ t, q (X+Y) t) - (∑ t, q X t) - (∑ t, q Y t) + (∑ t, q 0 t) = _
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, stack_apply]
  simp only [q, map_add, map_zero, pair_polar hM hP]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [polarBlock,fullBlock,LinearMap.add_apply,Pi.add_apply,block_eval,Fintype.sum_unique]
  rw [Finset.sum_comm (f := fun j r =>
    A i (j,r) * slotForms (slotCov V false) (slotCov V true) u j (X r) (Y i)),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  exact slot_polar (A:=A) (D:=D) (E:=E) hV u i r (X r) (Y i)

end
end GP.Nonlinear
