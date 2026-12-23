import NL.BlockCases
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# From exact row spaces to containment sums

Instead of counting all flags we bound the sum of the absolute values of
the exact-space contributions below each V. Every strict subspace lies
in a proper hyperplane cut of V so each step costs at most twice the
number of ambient linear functionals plus one.
-/
namespace GP.Nonlinear
open Module LinearMap
open scoped Classical
noncomputable section

def Isotropic {A : Type*} [Fintype A] (V : Submodule (ZMod 2) (A → ZMod 2)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, (∑ i, x i * y i) = 0

def RowsOrthogonal {A B : Type*} [Fintype A] (X : B → A → ZMod 2) : Prop :=
  ∀ i j, (∑ t, X i t * X j t) = 0

namespace Containment
open Finset

abbrev F := ZMod 2

variable {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [Fintype (Submodule F U)]

omit [FiniteDimensional F U] [Fintype (Submodule F U)] in
theorem hyperplane {W V : Submodule F U} (h : W < V) :
    ∃ f : U →ₗ[F] F, V ⊓ ker f < V ∧ W ≤ V ⊓ ker f := by
  obtain ⟨x,hx,hout⟩ := SetLike.exists_of_lt h
  obtain ⟨f,hf,hW⟩ := W.exists_dual_map_eq_bot_of_nmem hout
    (Module.Free.of_divisionRing F (U ⧸ W))
  have hlt : V ⊓ ker f < V := by
    apply lt_of_le_of_ne inf_le_left
    intro hc
    have hz : x ∈ V ⊓ ker f := (le_of_eq hc.symm) hx
    exact hf hz.2
  refine ⟨f,hlt,le_inf h.le ?_⟩
  intro y hy
  have hm : f y ∈ W.map f := ⟨y,hy,rfl⟩
  rw [hW] at hm
  exact hm

omit [FiniteDimensional F U] in
theorem split_lower (w : Submodule F U → ℝ) (V : Submodule F U) :
    (∑ W with W ≤ V, w W) = (∑ W with W < V, w W) + w V := by
  have h : (univ.filter fun W => W ≤ V).erase V = (univ.filter fun W => W < V) := by
    ext W
    simp only [mem_erase,mem_filter,mem_univ,true_and]
    exact and_comm.trans lt_iff_le_and_ne.symm
  rw [← h, Finset.sum_erase_add _ w (by simp)]

/-- A strict predecessor lies beneath some ambient hyperplane cut.
All weights are nonnegative, so overcounting is valid. -/
theorem proper_bound [Fintype (U →ₗ[F] F)]
    (w : Submodule F U → ℝ) (hw : ∀ W, 0 ≤ w W) (V : Submodule F U)
    {L : ℝ} (hL : 0 ≤ L)
    (hsub : ∀ W : Submodule F U, W < V → (∑ T with T ≤ W, w T) ≤ L) :
    (∑ W with W < V, w W) ≤ (2:ℝ)^(finrank F U) * L := by
  let cut (f : U →ₗ[F] F) := V ⊓ ker f
  let T := univ.filter (fun f => cut f < V)
  have hcard : Fintype.card (U →ₗ[F] F) = 2 ^ finrank F U := by
    rw [Module.card_eq_pow_finrank (K := F) (V := U →ₗ[F] F),
      Module.finrank_linearMap F F U F, finrank_self, mul_one, ZMod.card]
  calc
    _ ≤ ∑ W : Submodule F U, ∑ f ∈ T, if W ≤ cut f then w W else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro W _
      split_ifs with h
      · obtain ⟨f,hf,hle⟩ := hyperplane h
        have hmem : f ∈ T := mem_filter.mpr ⟨mem_univ _, hf⟩
        have h' := Finset.single_le_sum (s := T) (f := fun g => if W ≤ cut g then w W else 0)
          (fun _ _ => by dsimp only; split <;> simp [hw]) hmem
        simpa only [if_pos (show W ≤ cut f from hle)] using h'
      · exact sum_nonneg fun _ _ => by split <;> simp [hw]
    _ = ∑ f ∈ T, ∑ W with W ≤ cut f, w W := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _f ∈ T, L := Finset.sum_le_sum (fun _ hf => hsub _ (mem_filter.mp hf).2)
    _ ≤ (2:ℝ)^(finrank F U) * L := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hL
      have hcard' : T.card ≤ 2 ^ finrank F U := (card_le_univ T).trans_eq hcard
      exact_mod_cast hcard'

theorem majorize [Fintype (U →ₗ[F] F)]
    (w : Submodule F U → ℝ) (hw : ∀ W, 0 ≤ w W) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ V : Submodule F U, w V ≤ B + ∑ W with W < V, w W)
    (d : ℕ) (V : Submodule F U) (hd : finrank F V ≤ d) :
    (∑ W with W ≤ V, w W) ≤ (2:ℝ)^((finrank F U+2)*d)*B := by
  induction d generalizing V with
  | zero =>
    have hnone : (univ.filter fun W : Submodule F U => W < V) = ∅ := by
      ext W
      simp
      exact fun h => by have := Submodule.finrank_lt_finrank_of_lt h; omega
    have h := ht V
    rw [split_lower]
    simpa [hnone] using (show (∑ W with W < V, w W) + w V ≤
      (2:ℝ)^((finrank F U+2)*0)*B by simpa [hnone] using h)
  | succ d ih =>
    let L := (2:ℝ)^((finrank F U+2)*d)*B
    have hL : B ≤ L := le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))
    have hstep : (∑ W with W < V, w W) ≤ (2:ℝ)^(finrank F U) * L := by
      apply proper_bound w hw V (hB.trans hL)
      intro W hW
      exact ih W (by have := Submodule.finrank_lt_finrank_of_lt hW; omega)
    have hQL : L ≤ (2:ℝ)^(finrank F U) * L :=
      le_mul_of_one_le_left (hB.trans hL) (one_le_pow₀ (by norm_num))
    have rhs : (2:ℝ)^((finrank F U+2)*(d+1))*B = 4*(2:ℝ)^(finrank F U)*L := by
      dsimp only [L]
      rw [Nat.mul_succ, pow_add, pow_add (2:ℝ) (finrank F U) 2]
      ring
    rw [split_lower, rhs]
    linarith only [ht V,hstep,hQL,hL,hB]

variable {A B : Type*} [Fintype A] [Fintype B]

omit [Fintype B] in
theorem rows_iff (X : B → A → F) :
    RowsOrthogonal X ↔ Isotropic (Submodule.span F (Set.range X)) := by
  constructor
  · intro h x hx y hy
    have left (i : B) : (∑ t, X i t * y t) = 0 := by
      induction hy using Submodule.span_induction with
      | mem u hu => obtain ⟨j,rfl⟩ := hu; exact h i j
      | zero => simp
      | add u v _ _ h₁ h₂ => simp [mul_add,sum_add_distrib,h₁,h₂]
      | smul a u _ h₁ =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (X i _) a, ← mul_sum, h₁, mul_zero]
    induction hx using Submodule.span_induction with
    | mem u hu => obtain ⟨i,rfl⟩ := hu; exact left i
    | zero => simp
    | add u v _ _ h₁ h₂ => simp [add_mul,sum_add_distrib,h₁,h₂]
    | smul a u _ h₁ => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,h₁,mul_zero]
  · intro h i j
    exact h _ (Submodule.subset_span (Set.mem_range_self i))
      _ (Submodule.subset_span (Set.mem_range_self j))

omit [FiniteDimensional F U] in
private theorem containment_eq [DecidableEq B] (f : (B → U) → ℝ) [Fintype U]
    (V : Submodule F U) [Fintype V] :
    (∑ X : B → V, f (fun i => (X i).val)) =
      ∑ W with W ≤ V, ∑ X with Submodule.span F (Set.range X) = W, f X := by
  let K := fun X : B → U => Submodule.span F (Set.range X)
  let e : (B → V) ≃ {X : B → U // K X ≤ V} := {
    toFun := fun X => ⟨fun i => (X i).val, Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact (X i).property)⟩
    invFun := fun X i => ⟨X.val i, X.property (Submodule.subset_span (Set.mem_range_self i))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have he : (∑ X : B → V, f (fun i => (X i).val)) = ∑ X with K X ≤ V, f X := by
    rw [Finset.sum_subtype _ (p := fun X => K X ≤ V) (by simp) f]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he]
  refine (sum_fiberwise_of_maps_to (s:=univ.filter fun X => K X ≤ V)
    (t:=univ.filter fun W => W ≤ V) (g:=K)
    (fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩) f).symm.trans ?_
  · apply sum_congr rfl
    intro W hW
    have hle := (mem_filter.mp hW).2
    apply sum_congr _ (fun _ _ => rfl)
    ext X
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => h.2, fun h => ⟨le_trans (le_of_eq h) hle,h⟩⟩



omit [FiniteDimensional F U] in
theorem abs_strict (w : Submodule F U → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ V, w V ≠ 0 → |∑ W with W ≤ V, w W| ≤ B) (V : Submodule F U) :
    |w V| ≤ B + ∑ W with W < V, |w W| := by
  by_cases hz : w V = 0
  · rw [hz, abs_zero]
    exact add_nonneg hB (sum_nonneg fun _ _ => abs_nonneg _)
  have hv := h V hz
  rw [split_lower] at hv
  calc
    _ = |(∑ W with W < V, w W) + w V - (∑ W with W < V, w W)| := by
      rw [add_sub_cancel_left]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hv (Finset.abs_sum_le_sum_abs _ _))

theorem iso_generic [DecidableEq A] [DecidableEq B] (f : (B → A → F) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ V : Submodule F (A → F), Isotropic V →
      |∑ X : B → V, f (fun i => (X i).val)| ≤ L) :
    |∑ X, if RowsOrthogonal X then f X else 0| ≤
      (2:ℝ)^((Fintype.card A+2)*Fintype.card A)*L := by
  letI : Finite (Submodule F (A → F)) := Finite.of_injective SetLike.coe SetLike.coe_injective
  letI : Fintype (Submodule F (A → F)) := Fintype.ofFinite _
  letI : Finite ((A → F) →ₗ[F] F) := Finite.of_injective
    (fun f : (A → F) →ₗ[F] F => (f : (A → F) → F)) (fun _ _ h => LinearMap.ext (congrFun h))
  letI : Fintype ((A → F) →ₗ[F] F) := Fintype.ofFinite _
  let K := fun X : B → A → F => Submodule.span F (Set.range X)
  let w := fun V : Submodule F (A → F) =>
    if Isotropic V then ∑ X with K X = V, f X else 0
  have htotal : (∑ X, if RowsOrthogonal X then f X else 0) = ∑ V, w V := by
    rw [← Finset.univ.sum_fiberwise K]
    apply sum_congr rfl
    intro V _
    have he : ∀ X ∈ univ.filter (fun X => K X = V), RowsOrthogonal X ↔ Isotropic V := by
      intro X hX
      exact (rows_iff X).trans (by rw [← (mem_filter.mp hX).2])
    by_cases hv : Isotropic V
    · simp only [w, if_pos hv]
      exact sum_congr rfl (fun X hX => if_pos ((he X hX).mpr hv))
    · simp only [w, if_neg hv]
      exact sum_eq_zero (fun X hX => if_neg (mt (he X hX).mp hv))
  have h : ∀ V, w V ≠ 0 → |∑ W with W ≤ V, w W| ≤ L := by
    intro V hn
    have hv : Isotropic V := by
      apply Classical.byContradiction
      intro h
      simp [w,h] at hn
    have hv' := hb V hv
    rw [containment_eq] at hv'
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) hv'
    intro W hW
    have hle := (mem_filter.mp hW).2
    have hw : Isotropic W := fun x hx y hy => hv x (hle hx) y (hle hy)
    exact if_pos hw
  have ht := majorize (fun V => |w V|) (fun _ => abs_nonneg _) hL
    (abs_strict w hL h) (finrank F (A → F)) ⊤ (Submodule.finrank_le _)
  rw [htotal]
  apply le_trans (abs_sum_le_sum_abs _ _)
  simpa [Module.finrank_pi] using ht

end Containment

theorem isotropic_expansion_bound {s n : ℕ} (f : (Fin n → (Fin s × Bool) → ZMod 2) → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ V : Submodule (ZMod 2) ((Fin s × Bool) → ZMod 2),
      Isotropic V → |∑ X : Fin n → V, f (fun i => (X i).val)| ≤ B) :
    |∑ X, if RowsOrthogonal X then f X else 0| ≤ (2:ℝ)^(10*s^2)*B := by
  apply (Containment.iso_generic f B hB hb).trans
  apply mul_le_mul_of_nonneg_right _ hB
  apply pow_le_pow_right₀ (by norm_num)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) s]

theorem Isotropic.dim_le {s : ℕ} {V : Submodule (ZMod 2) ((Fin s × Bool) → ZMod 2)}
    (hV : Isotropic V) : finrank (ZMod 2) V ≤ s := by
  let w : (Fin s × Bool) → V →ₗ[ZMod 2] ZMod 2 := fun i =>
    (LinearMap.proj (φ := fun _ : Fin s × Bool => ZMod 2) i).domRestrict V
  have hw : Function.Injective (fun x i => w i x) :=
    fun _ _ h => Subtype.ext h
  have hz : (∑ i, squareForm (w i)) = 0 := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.sum_apply, squareForm, LinearMap.smulRight_apply,
      LinearMap.smul_apply,smul_eq_mul, LinearMap.zero_apply]
    exact hV _ x.property _ y.property
  have h := gram_lower w hw
  rw [hz] at h
  rw [LinearMap.range_zero,finrank_bot] at h
  simp at h
  omega

end
end GP.Nonlinear
