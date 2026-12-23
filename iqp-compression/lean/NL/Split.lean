import NL.Offset
import NL.Amplify
import NL.SpectralCubic

/-!
# Splitting the two banks of controls

An ordered-pair array contributes to a cubic by forgetting the order of
each off-diagonal pair. Diagonal entries are ignored. Conversely, a
coefficient array supported on triples with exactly one control lifts by
using just the strictly upper triangular entries of the two arrays.
-/
namespace GP.Nonlinear
open Amplify Finset SpectralCubic
noncomputable section
local notation "k" => ZMod 2
variable {n p : ℕ}

namespace Split

def wires (a : Fin p ⊕ Fin p) (i j : Fin n) : Finset (CSite n p) :=
  {Sum.inr a, Sum.inl i, Sum.inl j}

def bank (M Z : Amplify.Draw p (Offset n)) : Fin p ⊕ Fin p → Offset n :=
  Sum.elim (fun a => Z (Pi.basisFun k (Fin p) a)) (fun a => M (Pi.basisFun k (Fin p) a))

lemma wires_valid (a : Fin p ⊕ Fin p) {i j : Fin n} (hij : i ≠ j) :
    wires a i j ∈ (univ : Finset (CSite n p)).powersetCard 3 := by
  simp [wires, mem_powersetCard, hij]

lemma wires_invalid (a : Fin p ⊕ Fin p) (i : Fin n) :
    wires a i i ∉ (univ : Finset (CSite n p)).powersetCard 3 := by
  simp [wires, mem_powersetCard]

lemma wires_swap (a : Fin p ⊕ Fin p) (i j : Fin n) : wires a i j = wires a j i := by
  ext x
  simp [wires, or_comm, or_assoc, or_left_comm]

end Split

open Split

/-- The last control bank drives the core M. The middle bank drives the offset Z. -/
def shift (M Z : Amplify.Draw p (Offset n)) : CInput n p := fun t =>
  ∑ a : Fin p ⊕ Fin p, ∑ ij : Fin n × Fin n,
    if t.val = wires a ij.1 ij.2 then bank M Z a ij else 0

theorem shift_add (M Z M' Z' : Amplify.Draw p (Offset n)) :
    shift (M + M') (Z + Z') = shift M Z + shift M' Z' := by
  have hb (a : Fin p ⊕ Fin p) (ij : Fin n × Fin n) :
      bank (M + M') (Z + Z') a ij = bank M Z a ij + bank M' Z' a ij := by
    cases a <;> rfl
  funext t
  simp only [shift, Pi.add_apply, hb, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro ij _
  split <;> simp

namespace Split

lemma read_entry (a : Fin p ⊕ Fin p) (i j : Fin n) (r : k) (w : CPoint n p) :
    (∑ t : CTrip n p, (if t.val = wires a i j then r else 0) * term t w) =
      (if i = j then 0 else r) * (cCoord w (Sum.inr a) * (w.1.1 i * w.1.1 j)) := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, zero_mul]
    exact sum_eq_zero fun t _ => by
      have hn : t.val ≠ wires a i i := fun he => wires_invalid a i (he ▸ t.property)
      rw [if_neg hn, zero_mul]
  let u : CTrip n p := ⟨wires a i j, wires_valid a h⟩
  rw [if_neg h, sum_eq_single_of_mem u (mem_univ _)]
  · rw [if_pos rfl]
    exact congrArg (r * ·) (term_triple u (i := Sum.inr a) (j := Sum.inl i)
      (l := Sum.inl j) rfl w)
  · intro t _ ht
    rw [if_neg (show t.val ≠ wires a i j from fun he => ht (Subtype.ext he)), zero_mul]

lemma draw_coord (M : Amplify.Draw p (Offset n)) (u : CDir p) (ij : Fin n × Fin n) :
    ∑ a, u a * M (Pi.basisFun k (Fin p) a) ij = M u ij := by
  have h := congrFun (congrArg M ((Pi.basisFun k (Fin p)).sum_repr u)) ij
  simpa only [map_sum, map_smul, sum_apply, Pi.basisFun_repr, Pi.smul_apply, smul_eq_mul] using h

lemma draw_quad (M : Amplify.Draw p (Offset n)) (u : CDir p) (x : CDir n) :
    (∑ a, ∑ ij : Fin n × Fin n, offDiag (M (Pi.basisFun k (Fin p) a)) ij *
        (u a * (x ij.1 * x ij.2))) = quadVal (offDiag (M u)) x := by
  rw [sum_comm]
  apply sum_congr rfl
  intro ij _
  by_cases he : ij.1 = ij.2
  · simp [offDiag, he]
  simp only [offDiag, if_neg he, ← mul_assoc, ← sum_mul]
  simp_rw [mul_comm _ (u _)]
  rw [draw_coord]

lemma read_shift (M Z : Amplify.Draw p (Offset n)) (x : CDir n) (v u : CDir p) :
    (∑ t, shift M Z t * term t ((x,v),u)) =
      quadVal (offDiag (Z v)) x + quadVal (offDiag (M u)) x := by
  simp only [shift, sum_mul]
  rw [sum_comm]
  have h (a : Fin p ⊕ Fin p) :
      (∑ t : CTrip n p, ∑ ij : Fin n × Fin n,
        (if t.val = wires a ij.1 ij.2 then bank M Z a ij else 0) * term t ((x,v),u)) =
      ∑ ij : Fin n × Fin n, offDiag (bank M Z a) ij *
        (cCoord ((x,v),u) (Sum.inr a) * (x ij.1 * x ij.2)) := by
    rw [sum_comm]
    exact sum_congr rfl fun ij _ => read_entry a ij.1 ij.2 _ _
  simp_rw [h]
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (draw_quad Z v x) (draw_quad M u x)

end Split

theorem cubicPhase_shift (b : CPoint n p → k) (X : CInput n p)
    (M Z : Amplify.Draw p (Offset n)) (x : CDir n) (v u : CDir p) :
    cubicPhase b (X + shift M Z) ((x,v),u) = cubicPhase b X ((x,v),u) +
      quadVal (offDiag (M u)) x + quadVal (offDiag (Z v)) x := by
  have h := read_shift M Z x v u
  unfold term at h
  simp only [cubicPhase, Pi.add_apply, add_mul, sum_add_distrib, h]
  abel

/-- A residual has no one-control triples. -/
def Residual (X : CInput n p) : Prop := ∀ (a : Fin p ⊕ Fin p) (i j : Fin n),
  cEntry X {Sum.inr a, Sum.inl i, Sum.inl j} = 0

theorem residual_side {X Y : CInput n p} (h : Residual X) (hs : cubicSide X = cubicSide Y) :
    Residual Y := by
  intro a i j
  calc
    _ = cEntry X {Sum.inr a, Sum.inl i, Sum.inl j} :=
      congrFun hs.symm (a,Sum.inl i,Sum.inl j)
    _ = 0 := h a i j

theorem cubicSide_sub (X Y : CInput n p) :
    cubicSide (X - Y) = cubicSide X - cubicSide Y := by
  funext q
  simp only [cubicSide, Pi.sub_apply, cEntry]
  split <;> simp

theorem cubicSide_add (X Y : CInput n p) :
    cubicSide (X + Y) = cubicSide X + cubicSide Y := by
  funext q
  simp only [cubicSide, Pi.add_apply, cEntry]
  split <;> simp

namespace Split

lemma sorted_match {a b : Fin p ⊕ Fin p} {i j r s : Fin n} (hij : i < j) (hrs : r < s)
    (h : wires a i j = wires b r s) : a = b ∧ i = r ∧ j = s := by
  have ha : Sum.inr a ∈ wires b r s := h ▸ (by simp [wires] : Sum.inr a ∈ wires a i j)
  have hi : Sum.inl i ∈ wires b r s := h ▸ (by simp [wires] : Sum.inl i ∈ wires a i j)
  have hj : Sum.inl j ∈ wires b r s := h ▸ (by simp [wires] : Sum.inl j ∈ wires a i j)
  simp only [wires, mem_insert, mem_singleton, Sum.inr.injEq, Sum.inl.injEq,
    reduceCtorEq, or_false, false_or] at ha hi hj
  exact ⟨ha, by omega, by omega⟩

def extract (X : CInput n p) (a : Fin p ⊕ Fin p) : Offset n :=
  fun ij => if ij.1 < ij.2 then cEntry X (wires a ij.1 ij.2) else 0

def liftDraw (X : CInput n p) (g : Fin p → Fin p ⊕ Fin p) : Amplify.Draw p (Offset n) :=
  (Pi.basisFun k (Fin p)).constr k (fun r => extract X (g r))

lemma bank_lift (X : CInput n p) (a : Fin p ⊕ Fin p) :
    bank (liftDraw X Sum.inr) (liftDraw X Sum.inl) a = extract X a := by
  cases a <;> simp only [bank, Sum.elim_inl, Sum.elim_inr, liftDraw, Basis.constr_basis]

lemma shift_lift_lt (X : CInput n p) (a : Fin p ⊕ Fin p) {i j : Fin n} (hij : i < j) :
    cEntry (shift (liftDraw X Sum.inr) (liftDraw X Sum.inl)) (wires a i j) =
      cEntry X (wires a i j) := by
  rw [cEntry, dif_pos (wires_valid a hij.ne)]
  simp only [shift, bank_lift, extract]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · rw [sum_eq_single_of_mem (i,j) (mem_univ _)]
    · simp [hij]
    · rintro ⟨r,s⟩ _ hrs
      split
      next he =>
        split
        next hlt =>
          obtain ⟨-,rfl,rfl⟩ := sorted_match hij hlt he
          exact (hrs rfl).elim
        · rfl
      · rfl
  · intro b _ hb
    apply sum_eq_zero
    rintro ⟨r,s⟩ _
    split
    next he =>
      split
      next hlt => exact (hb (sorted_match hij hlt he).1.symm).elim
      · rfl
    · rfl

lemma shift_lift (X : CInput n p) (a : Fin p ⊕ Fin p) (i j : Fin n) :
    cEntry (shift (liftDraw X Sum.inr) (liftDraw X Sum.inl)) (wires a i j) =
      cEntry X (wires a i j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact shift_lift_lt X a h
  · simp only [cEntry, dif_neg (wires_invalid a i)]
  · rw [wires_swap]
    exact shift_lift_lt X a h

end Split

theorem exists_residual (X : CInput n p) :
    ∃ (X0 : CInput n p) (M Z : Amplify.Draw p (Offset n)),
      Residual X0 ∧ X = X0 + shift M Z := by
  let M := liftDraw X Sum.inr
  let Z := liftDraw X Sum.inl
  refine ⟨X - shift M Z, M, Z, ?_, (sub_add_cancel X _).symm⟩
  intro a i j
  change cubicSide (X - shift M Z) (a,Sum.inl i,Sum.inl j) = 0
  rw [cubicSide_sub, Pi.sub_apply, sub_eq_zero]
  exact (shift_lift X a i j).symm

namespace Split

lemma wires_last (i j : Fin n) (a : Fin p ⊕ Fin p) :
    ({Sum.inl i, Sum.inl j, Sum.inr a} : Finset (CSite n p)) = wires a i j := by
  ext x
  simp [wires, or_comm, or_assoc, or_left_comm]

lemma inr_zero (x : CDir n) (a : Fin p ⊕ Fin p) :
    cCoord ((x,0),0) (Sum.inr a) = 0 := by cases a <;> rfl

lemma inl_zero (v u : CDir p) (i : Fin n) :
    cCoord ((0,v),u) (Sum.inl i) = 0 := rfl

lemma term_side (t : CTrip n p) (X Y : CInput n p) (hs : cubicSide X = cubicSide Y)
    (x : CDir n) (v u : CDir p) :
    X t = Y t ∨ term t ((x,v),u) = term t ((x,0),0) := by
  have h (a : Fin p ⊕ Fin p) (i j : CSite n p) (he : t.val = {Sum.inr a,i,j}) :
      X t = Y t := by
    rw [← cEntry_val X t, ← cEntry_val Y t, he]
    exact congrFun hs (a,i,j)
  obtain ⟨i,j,l,-,-,-,he⟩ := card_eq_three.mp (mem_powersetCard.mp t.property).2
  rcases i with i | i
  · rcases j with j | j
    · rcases l with l | l
      · right
        rw [term_triple t he, term_triple t he]
        rfl
      · exact Or.inl (h l _ _ (he.trans (wires_last i j l)))
    · rw [Finset.insert_comm] at he
      exact Or.inl (h j _ _ he)
  · exact Or.inl (h i _ _ he)

end Split

/-- The entire control-dependent part of the phase is determined by the side. -/
theorem same_control (b : CPoint n p → k) (X Y : CInput n p) (hs : cubicSide X = cubicSide Y)
    (x : CDir n) (v u : CDir p) :
    cubicPhase b X ((x,v),u) - cubicPhase b X ((x,0),0) =
      cubicPhase b Y ((x,v),u) - cubicPhase b Y ((x,0),0) := by
  unfold cubicPhase
  rw [add_sub_add_comm, add_sub_add_comm (b ((x,v),u)) (∑ t, Y t * _),
    ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [← mul_sub, ← mul_sub]
  rcases term_side t X Y hs x v u with he | he
  · rw [he]
  · unfold term at he
    rw [he, sub_self, mul_zero, mul_zero]

theorem residual_bit (X : CInput n p) (h : Residual X) (v u : CDir p) (x y : CDir n) :
    bit X ((0,v),u) ((x,0),0) ((y,0),0) = 0 := by
  apply sum_eq_zero
  intro t _
  obtain ⟨i,j,l,-,-,-,he⟩ := card_eq_three.mp (mem_powersetCard.mp t.property).2
  rw [d3_term t he]
  rcases i with i | i <;> rcases j with j | j <;> rcases l with l | l <;>
    simp only [inr_zero, inl_zero, zero_mul, mul_zero, zero_add, add_zero]
  · rw [← cEntry_val X t, he, wires_last]
    rw [show cEntry X (wires l i j) = 0 from h l i j, zero_mul]
  · rw [← cEntry_val X t, he, Finset.insert_comm, h, zero_mul]
  · rw [← cEntry_val X t, he, h, zero_mul]

theorem residual_affine (b : CPoint n p → k) (hb : Public b) (X : CInput n p)
    (h : Residual X) (v u : CDir p) :
    ∃ (f : CDir n →ₗ[k] k) (c : k), ∀ x, cubicPhase b X ((x,v),u) =
      cubicPhase b X ((x,0),0) + (f x + c) := by
  let F := cubicPhase b X
  let c := F ((0,v),u) - F 0
  let g (x : CDir n) := (F ((x,v),u) - F ((x,0),0)) - c
  have add (x y : CDir n) : g (x+y) = g x + g y := by
    rw [← sub_eq_zero]
    calc
      _ = d3 F ((0,v),u) ((x,0),0) ((y,0),0) := by
        simp only [d3, g, c, Prod.mk_add_mk, zero_add, add_zero]
        abel
      _ = _ := by rw [show F = cubicPhase b X from rfl, bit_spec b hb, residual_bit X h]
  have gz : g 0 = 0 := sub_self _
  let f : CDir n →ₗ[k] k := {
    toFun := g
    map_add' := add
    map_smul' := fun a x => by
      rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) a with rfl | rfl <;> simp [gz]
  }
  refine ⟨f,c,fun x => ?_⟩
  change F ((x,v),u) = F ((x,0),0) + (g x + c)
  unfold g
  abel

theorem shift_quad (M : Amplify.Draw p (Offset n)) (u : CDir p) (x : CDir n) :
    quadVal (offDiag (M u)) x =
      ∑ j, u j * quadVal (offDiag (M (Pi.single j 1))) x := by
  rw [← draw_quad]
  simp only [Pi.basisFun_apply, quadVal, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun ij _ => mul_left_comm _ _ _

end
end GP.Nonlinear
