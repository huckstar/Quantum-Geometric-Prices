import NL.BlockCancel
import NL.BlockDraw

/-! The good event is uniform over all admissible weights and pairs.
The union incurs a cost only for the label tuple and row subspace. -/
namespace GP.Nonlinear
open Module LinearMap Finset
open scoped Classical
noncomputable section
local notation "k" => ZMod 2
namespace BlockDraw
variable {n p b s : ℕ}

theorem union_count {U V : Type*} [Finite U] [Finite V] (P : U → Prop) (Q : V → U → Prop)
    {B C : ℕ} (hp : ∀ x, P x → ∃ y, Q y x)
    (hb : ∀ y, Nat.card {x // Q y x} * B ≤ C) :
    Nat.card {x // P x} * B ≤ Nat.card V * C := by
  letI : Fintype U := Fintype.ofFinite _
  letI : Fintype V := Fintype.ofFinite _
  let S := fun y => univ.filter (Q y)
  have hs : (univ.filter P) ⊆ univ.biUnion S := by
    intro x hx
    obtain ⟨y,hy⟩ := hp x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply (Nat.mul_le_mul_right B ((card_le_card hs).trans card_biUnion_le)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _y : V, C := by
      apply sum_le_sum
      intro y _
      simpa only [S,Nat.card_eq_fintype_card,Fintype.card_subtype] using hb y
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

abbrev Index (p s : ℕ) := (Fin s → CDir p) × Submodule k (Slot s → k)

theorem index_count (p s : ℕ) : Nat.card (Index p s) ≤ 2^(p*s + 4*s^2) := by
  rw [Index,Nat.card_prod,pow_add]
  apply Nat.mul_le_mul
  · simp [CDir,Nat.card_eq_fintype_card,ZMod.card,← pow_mul]
  · apply (subspace_count (V:=Slot s → k)).trans
    rw [Module.finrank_pi,Nat.card_eq_fintype_card,ZMod.card,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
    exact le_of_eq (congrArg (fun t : ℕ => 2^t) (by ring))

def onIndex (hn : 2*b ≤ n) (a : Index p s) (R : Draw k (Fin p) (Fin b)) : Prop :=
  99*s ≤ 100 * finrank k (range (combineLabels a.1)) ∧ Isotropic a.2 ∧
    99*s ≤ 100 * finrank k a.2 ∧
    badPolar (slotForms (slotCov a.2 false) (slotCov a.2 true) a.1)
      (commonSlot (slotCov a.2 true)) (row hn) (col hn) (60*p*s) R

theorem index_tail (hn : 2*b ≤ n) (hs : 50 ≤ s) (hp : 0 < p)
    (hb : 2000*p ≤ b) (a : Index p s) :
    Nat.card {R // onIndex hn a R} * 2^(60*p*s) ≤
      2^(s^2) * Nat.card (Draw k (Fin p) (Fin b)) := by
  rcases a with ⟨u,V⟩
  by_cases hnon : Nonempty {R // onIndex hn (u,V) R}
  · obtain ⟨R,hu,hV,hd,_⟩ := hnon
    let P := badPolar (slotForms (slotCov V false) (slotCov V true) u)
      (commonSlot (slotCov V true)) (row hn) (col hn) (60*p*s)
    have hle : Nat.card {R // onIndex hn (u,V) R} ≤ Nat.card {R // P R} := by
      exact Nat.card_le_card_of_injective (fun x => ⟨x.val,x.property.2.2.2⟩)
        (fun _ _ h => Subtype.ext (congrArg (fun z : {R // P R} => z.val) h))
    apply (Nat.mul_le_mul_right _ hle).trans
    have ht := polar_badRank (slotCov V false) (slotCov V true) u (slot_pairs V)
      (by simpa only [Fintype.card_fin] using hd)
      (by simpa only [Fintype.card_fin] using hu)
      (by simpa only [Fintype.card_fin] using hs)
      (by simpa only [Fintype.card_fin] using hp)
      (row hn) (col hn) (by simpa only [Fintype.card_fin] using hb)
    simp only [Fintype.card_fin] at ht
    apply ht.trans
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    rw [sq]
    exact Nat.mul_le_mul hV.dim_le hV.dim_le
  · letI : IsEmpty {R // onIndex hn (u,V) R} := not_nonempty_iff.mp hnon
    rw [Nat.card_of_isEmpty,zero_mul]
    exact Nat.zero_le _

theorem bad_implies (hn : 2*b ≤ n) (d : Amplify.Draw p (Offset n))
    (h : ¬GoodCore (drawCore d) s) :
    ∃ a : Index p s, onIndex hn a (cross hn d) := by
  apply Classical.byContradiction
  intro hne
  apply h
  apply goodCore_of_rank (drawCore_polar d)
  intro u V D hD hu hV hd
  apply le_of_not_gt
  intro hbad
  exact hne ⟨(u,V),hu,hV,hd,coreMatrix d,D,rfl,(by simpa only [Fintype.card_fin] using hD),hbad.le⟩

theorem pull_index_tail (hn : 2*b ≤ n) (hs : 50 ≤ s) (hp : 0 < p)
    (hb : 2000*p ≤ b) (a : Index p s) [Finite (Amplify.Draw p (Offset n))] :
    Nat.card {d // onIndex hn a (cross hn d)} * 2^(60*p*s) ≤
      2^(s^2) * Nat.card (Amplify.Draw p (Offset n)) := by
  have h := pullback (cross hn) (cross_surjective hn) (onIndex hn a)
  apply Nat.le_of_mul_le_mul_right _
    (Nat.card_pos (α:=Draw k (Fin p) (Fin b)))
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ h).trans
  rw [mul_right_comm, mul_right_comm (2^(s^2))]
  exact Nat.mul_le_mul_right _ (index_tail hn hs hp hb a)

end BlockDraw
open BlockDraw

/-- A uniform high-probability bound, before taking any asymptotic limit. -/
theorem drawCore_uniform (n p s : ℕ) [Fintype (Amplify.Draw p (Offset n))]
    (hn : 4000 * p ≤ n) (hs : 50 ≤ s) (hp : 0 < p) :
    (univ.filter (fun d : Amplify.Draw p (Offset n) => ¬GoodCore (drawCore d) s)).card *
      2^(60*p*s) ≤ 2^(p*s + 5*s^2) * Fintype.card (Amplify.Draw p (Offset n)) := by
  have h : 2 * (2000*p) ≤ n := by omega
  letI : Finite (Submodule k (Slot s → k)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  have ht := union_count (fun d : Amplify.Draw p (Offset n) => ¬GoodCore (drawCore d) s)
    (fun a d => onIndex h a (cross h d)) (bad_implies h)
    (fun a => pull_index_tail h hs hp le_rfl a)
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at ht
  apply ht.trans
  rw [← mul_assoc, ← Nat.card_eq_fintype_card]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_right _ (index_count p s)).trans
  rw [← pow_add]
  exact le_of_eq (congrArg (fun t : ℕ => 2^t) (by ring))


theorem drawCore_coverage (n p s : ℕ) [Fintype (Amplify.Draw p (Offset n))]
    (hn : 4000*p ≤ n) (hs : 50 ≤ s) (hp : 0 < p) (hcut : p*s+5*s^2+8 ≤ 60*p*s) :
    256 * (univ.filter (fun d : Amplify.Draw p (Offset n) => ¬GoodCore (drawCore d) s)).card ≤
      Fintype.card (Amplify.Draw p (Offset n)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(p*s+5*s^2) from pow_pos (by decide) _)
  apply le_trans _ (drawCore_uniform n p s hn hs hp)
  rw [← mul_assoc, mul_comm _ (card _)]
  apply Nat.mul_le_mul_left
  rw [show (256:ℕ) = 2^8 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) hcut

end
end GP.Nonlinear
