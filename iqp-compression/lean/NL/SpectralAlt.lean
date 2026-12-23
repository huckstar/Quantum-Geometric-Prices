import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Moments of kernels of uniform alternating binary forms

Conditioning a nonzero vector to lie in the left radical removes its row
and column. The residual form is uniform on the complement. The resulting
induction yields the second-moment constant 15, and an eleventh moment
which gives the desired nullity probability without counting Grassmannians.
-/
namespace GP.Nonlinear
open Module LinearMap
open scoped Classical BigOperators
noncomputable section

local notation "k" => ZMod 2

/-- Alternating bilinear forms over the binary field. -/
def AltForm (V : Type*) [AddCommGroup V] [Module k V] :=
  {A : V →ₗ[k] V →ₗ[k] k // ∀ v, A v v = 0}

namespace AltForm
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

instance instSubtype (V : Type*) [AddCommGroup V] [Module k V] :
    Coe (AltForm V) (V →ₗ[k] V →ₗ[k] k) where
  coe x := Subtype.val x

def form (A : AltForm V) : V →ₗ[k] V →ₗ[k] k := Subtype.val A

lemma self (A : AltForm V) (x : V) : A.form x x = 0 := Subtype.property A x

lemma skew (A : AltForm V) (x y : V) : A.form y x = - A.form x y := by
  have h := A.self (x+y)
  simp only [map_add, LinearMap.add_apply, self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

def nullSize (A : AltForm V) : ℕ := Nat.card (ker A.form)

instance instFinite [Finite V] : Finite (AltForm V) :=
  Finite.of_injective (fun A : AltForm V => fun x y => A.form x y)
    (fun _ _ h => Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y =>
      congrFun (congrFun h x) y))

instance instFintype [Finite V] : Fintype (AltForm V) := Fintype.ofFinite _

instance instNonempty : Nonempty (AltForm V) := ⟨⟨0, fun _ => rfl⟩⟩

structure Split (V W : Type*) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] where
  v : V
  L : V →ₗ[k] k
  P : V →ₗ[k] W
  i : W →ₗ[k] V
  Lv : L v = 1
  Pv : P v = 0
  Li : ∀ w, L (i w) = 0
  Pi : ∀ w, P (i w) = w
  decomp : ∀ x : V, L x • v + i (P x) = x

namespace Split
variable (s : Split V W)

def onKer (v : V) (L : V →ₗ[k] k) (hv : L v = 1) :
    Split V (ker L) where
  v := v
  L := L
  P := LinearMap.codRestrict _ (LinearMap.id - L.smulRight v)
    (by intro x; simp [mem_ker, hv])
  i := (ker L).subtype
  Lv := hv
  Pv := by apply Subtype.ext; simp [hv]
  Li := fun w => w.property
  Pi := by
    intro w
    apply Subtype.ext
    change (w : V) - L w • v = w
    simp [show L w = 0 from w.property]
  decomp := by
    intro x
    change L x • v + (x - L x • v) = x
    exact add_sub_cancel _ _

lemma exists_dual (v : V) (hv : v ≠ 0) : ∃ L : V →ₗ[k] k, L v = 1 := by
  obtain ⟨L,h,-⟩ := Submodule.exists_dual_map_eq_bot_of_nmem
    (show v ∉ (⊥ : Submodule k V) from hv) inferInstance
  exact ⟨L, (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ h⟩

def extract (A : AltForm V) : (W →ₗ[k] k) × AltForm W :=
  ⟨(A.form s.v).comp s.i, ⟨A.form.compl₁₂ s.i s.i, fun w => A.self (s.i w)⟩⟩

def pack (D : (W →ₗ[k] k) × AltForm W) : AltForm V :=
  let B := s.L.smulRight (D.1.comp s.P)
  ⟨D.2.form.compl₁₂ s.P s.P + B - B.flip, by
    intro x
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply,
      LinearMap.compl₁₂_apply, self, zero_add, sub_self]⟩

lemma pack_apply (D : (W →ₗ[k] k) × AltForm W) (x y : V) :
    (s.pack D).form x y = D.2.form (s.P x) (s.P y) +
      s.L x * D.1 (s.P y) - s.L y * D.1 (s.P x) := rfl

lemma extract_pack (D : (W →ₗ[k] k) × AltForm W) : s.extract (s.pack D) = D := by
  apply Prod.ext
  · apply LinearMap.ext
    intro w
    change (s.pack D).form s.v (s.i w) = D.1 w
    simp [pack_apply, s.Lv, s.Li, s.Pv, s.Pi]
  · apply Subtype.ext
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro w'
    change (s.pack D).form (s.i w) (s.i w') = D.2.form w w'
    simp [pack_apply, s.Li, s.Pi]

lemma pack_extract (A : AltForm V) : s.pack (s.extract A) = A := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (s.pack (s.extract A)).form x y = A.form x y
  rw [pack_apply]
  change A.form (s.i (s.P x)) (s.i (s.P y)) +
    s.L x * A.form s.v (s.i (s.P y)) - s.L y * A.form s.v (s.i (s.P x)) = _
  conv_rhs => rw [← s.decomp x, ← s.decomp y]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    self, mul_zero, zero_add, skew A s.v (s.i (s.P x))]
  ring

def bigEquiv : AltForm V ≃ (W →ₗ[k] k) × AltForm W :=
  ⟨s.extract, s.pack, s.pack_extract, s.extract_pack⟩

def vectorEquiv : V ≃ k × W where
  toFun x := (s.L x, s.P x)
  invFun d := d.1 • s.v + s.i d.2
  left_inv := s.decomp
  right_inv := by
    intro d
    simp [s.Lv, s.Pv, s.Li, s.Pi]


lemma pack_kills (D : (W →ₗ[k] k) × AltForm W) :
    (s.pack D).form s.v = 0 ↔ D.1 = 0 := by
  constructor
  · intro h
    have e := congrArg Prod.fst (s.extract_pack D)
    change ((s.pack D).form s.v).comp s.i = D.1 at e
    rw [h] at e
    exact e.symm.trans (by simp)
  · intro e
    apply LinearMap.ext
    intro x
    simp [s.pack_apply, s.Pv, e]

lemma kill_iff (B : AltForm W) (x : V) :
    x ∈ ker (s.pack (0,B)).form ↔ s.P x ∈ ker B.form := by
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro w
    have e := LinearMap.congr_fun h (s.i w)
    simpa [pack_apply, s.Pi] using e
  · intro h
    apply LinearMap.ext
    intro y
    simp [pack_apply, h]

def kernelEquiv (B : AltForm W) :
    ker (s.pack (0,B)).form ≃ k × ker B.form where
  toFun x := (s.L x.val, ⟨s.P x.val, (s.kill_iff B x.val).mp x.property⟩)
  invFun d := ⟨d.1 • s.v + s.i d.2.val, (s.kill_iff B _).mpr (by
    simp only [map_add, map_smul, s.Pv, smul_zero, zero_add, s.Pi]
    exact d.2.property)⟩
  left_inv x := Subtype.ext (s.decomp x.val)
  right_inv := by
    intro d
    apply Prod.ext
    · simp [s.Lv, s.Li]
    · apply Subtype.ext
      simp [s.Pv, s.Pi]

lemma nullSize_pack [Finite W] (B : AltForm W) :
    (s.pack (0,B)).nullSize = 2 * B.nullSize := by
  unfold nullSize
  rw [Nat.card_congr (s.kernelEquiv B), Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

end Split

variable [Finite V]

def mass (v : V) (t : ℕ) : ℕ :=
  ∑ A : AltForm V, if A.form v = 0 then A.nullSize ^ t else 0

def moment (V : Type*) [AddCommGroup V] [Module k V] [Finite V] (t : ℕ) : ℕ :=
  ∑ A : AltForm V, A.nullSize ^ t

namespace Split
variable [Finite W] (s : Split V W)

private lemma finiteDual (W : Type*) [AddCommGroup W] [Module k W] [Finite W] :
    Finite (W →ₗ[k] k) :=
  Finite.of_injective (fun f : W →ₗ[k] k => fun w => f w)
    (fun _ _ h => LinearMap.ext (congrFun h))

lemma mass_split (t : ℕ) :
    mass s.v t = 2^t * moment W t := by
  letI : Finite (W →ₗ[k] k) := finiteDual W
  letI : Fintype (W →ₗ[k] k) := Fintype.ofFinite _
  unfold mass moment
  calc
    _ = ∑ D : (W →ₗ[k] k) × AltForm W,
        if D.1 = 0 then (2 * D.2.nullSize) ^ t else 0 := by
      symm
      apply Fintype.sum_equiv s.bigEquiv.symm
      intro D
      change _ = if (s.pack D).form s.v = 0 then (s.pack D).nullSize ^ t else 0
      rw [s.pack_kills]
      rcases D with ⟨f,B⟩
      by_cases he : f = 0
      · subst f; simp [s.nullSize_pack]
      · simp [he]
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp [mul_pow, Finset.mul_sum]

include s
omit [Finite V] [Finite W] in
lemma vector_count : Nat.card V = 2 * Nat.card W := by
  rw [Nat.card_congr s.vectorEquiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card]

omit [Finite V] in
lemma form_count : Nat.card (AltForm V) = Nat.card W * Nat.card (AltForm W) := by
  letI : Finite (W →ₗ[k] k) := finiteDual W
  letI : Module.Finite k W := Module.Finite.of_finite
  rw [Nat.card_congr s.bigEquiv, Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := k) (V := W →ₗ[k] k),
    Module.natCard_eq_pow_finrank (K := k) (V := W),
    Module.finrank_linearMap k k W k, finrank_self, mul_one]

lemma weighted_mass (t b : ℕ) (hw : moment W t ≤ b * Nat.card (AltForm W)) :
    Nat.card V * mass s.v t ≤ 2^(t+1)*b*Nat.card (AltForm V) := by
  rw [s.mass_split, s.form_count, s.vector_count]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (2^t) hw)).trans_eq
  ring

end Split


lemma incidence [Fintype V] (t : ℕ) : moment V (t+1) = ∑ v : V, mass v t := by
  unfold mass moment
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro A
  have hc : A.nullSize = (Finset.univ.filter (fun v => A.form v = 0)).card := by
    unfold nullSize
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _ 
  rw [← Finset.sum_filter, Finset.sum_const, pow_succ,
    smul_eq_mul, mul_comm]
  exact congrArg (fun u => u * A.nullSize^t) hc

def factor : ℕ → ℕ
| 0 => 1
| t+1 => (2^(t+1)+1)*factor t

/-- Exact uniform-kernel moment bound, expressed as a count. -/
theorem moment_bound (t : ℕ) :
    ∀ (X : Type*) [AddCommGroup X] [Module k X] [Finite X],
      moment X t ≤ factor t * Nat.card (AltForm X) := by
  induction t with
  | zero =>
    intro X _ _ _
    simp [moment, factor, Nat.card_eq_fintype_card]
  | succ t ih =>
    intro X _ _ fin
    letI : Fintype X := Fintype.ofFinite _
    have hzero : mass (0:X) t ≤ factor t * Nat.card (AltForm X) := by
      simpa only [moment, mass, map_zero, if_true] using ih X
    have hnon : ∀ x : X, x ≠ 0 → Nat.card X * mass x t ≤
        2^(t+1) * factor t * Nat.card (AltForm X) := by
      intro x hx
      obtain ⟨L,hL⟩ := Split.exists_dual x hx
      exact (Split.onKer x L hL).weighted_mass _ _ (ih (ker L))
    have hsum : ∑ x ∈ ({0} : Finset X)ᶜ, mass x t ≤
        2^(t+1) * factor t * Nat.card (AltForm X) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := X))
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _x ∈ ({0} : Finset X)ᶜ, 2^(t+1) * factor t * Nat.card (AltForm X) :=
          Finset.sum_le_sum fun x hx => hnon x (by simpa using hx)
        _ ≤ _ := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card (α := X)]
          exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    rw [incidence, Fintype.sum_eq_sum_compl_add 0, factor, add_mul, add_mul, one_mul]
    exact Nat.add_le_add hsum hzero

theorem second_moment (V : Type*) [AddCommGroup V] [Module k V] [Finite V] :
    ∑ A : AltForm V, A.nullSize ^ 2 ≤ 15 * Nat.card (AltForm V) := by
  simpa only [show factor 2 = 15 by decide, moment] using moment_bound 2 V

/-- Counting bound for the set of alternating forms with nullity > 10. -/
theorem nullity_count (V : Type*) [AddCommGroup V] [Module k V] [Finite V] :
    2^55 * Nat.card {A : AltForm V // 2^11 ≤ A.nullSize} ≤
      4 * Nat.card (AltForm V) := by
  let bad := fun A : AltForm V => 2^11 ≤ A.nullSize
  have hp : 2^121 * Nat.card {A : AltForm V // bad A} ≤ moment V 11 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro A _
    split
    · rename_i h
      exact Nat.pow_le_pow_left (show 2^11 ≤ A.nullSize from h) 11
    · exact Nat.zero_le _
  have h := hp.trans (moment_bound 11 V)
  have hh : factor 11 ≤ 4*2^66 := by decide
  have hhh := h.trans (Nat.mul_le_mul_right (Nat.card (AltForm V)) hh)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^66)
  rw [← mul_assoc, ← pow_add, ← mul_assoc, mul_comm (2^66) 4]
  exact hhh

end AltForm
end
end GP.Nonlinear

