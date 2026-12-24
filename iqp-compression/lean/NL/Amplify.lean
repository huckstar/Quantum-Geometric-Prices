import NL.Encoder
import Mathlib.LinearAlgebra.Projection

/-!
Universal offset amplification in characteristic two, independent of
the rank of the decoder. The bad event is allowed to depend on the
offset label. Bit budgets are stated before converting to asymptotics.
-/
namespace GP.Nonlinear.Amplify
open Module Submodule Finset
noncomputable section
variable {p t : ℕ} {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]

abbrev Draw (p : ℕ) (R : Type*) [AddCommGroup R] [Module (ZMod 2) R] :=
  CDir p →ₗ[ZMod 2] R

/-- Independent labels give a full product, even for labels chosen in the union bound. -/
theorem offsetLift (z : Fin t → CDir p) (hz : LinearIndependent (ZMod 2) z)
    (y : Fin t → R) : ∃ d : Draw p R, ∀ i, d (z i) = y i := by
  obtain ⟨d,hd⟩ := ((Finsupp.linearCombination (ZMod 2) y).comp hz.repr).exists_extend
  refine ⟨d,fun i => ?_⟩
  let x : span (ZMod 2) (Set.range z) := ⟨z i,subset_span (Set.mem_range_self _)⟩
  have h := LinearMap.congr_fun hd x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hz.repr_eq_single i x rfl,
      Finsupp.linearCombination_single, one_smul] at h
  exact h

theorem large_independent (S : Finset (CDir p)) (ht : t + 14 ≤ p)
    (hs : Fintype.card (CDir p) < 12000 * S.card) :
    ∃ z : Fin t → CDir p, LinearIndependent (ZMod 2) z ∧ ∀ i, z i ∈ S := by
  classical
  let V := span (ZMod 2) (S : Set (CDir p))
  let inc : S → V := fun a => ⟨a, subset_span a.property⟩
  have hi : Function.Injective inc :=
    fun _ _ h => Subtype.ext (congrArg (fun a : V => (a : CDir p)) h)
  have hc := Fintype.card_le_of_injective inc hi
  rw [Fintype.card_coe, Module.card_fintype (Module.finBasis (ZMod 2) V),
      ZMod.card, Fintype.card_fin] at hc
  have hv : t ≤ finrank (ZMod 2) V := by
    by_contra! h
    have hlt := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 14 + finrank (ZMod 2) V ≤ p by omega)
    rw [pow_add] at hlt
    have hcard : Fintype.card (CDir p) = 2^p := by simp [CDir, ZMod.card]
    rw [hcard] at hs
    omega
  obtain ⟨v, hv', -, hv''⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) (S : Set (CDir p))
  exact ⟨v ∘ Fin.castLEEmb hv, hv''.comp _ (Fin.castLEEmb hv).injective, fun i => hv' _⟩

variable [DecidableEq R] [Fintype R] [Fintype (Draw p R)]

/-- A direct injection compares a constrained draw with an arbitrary draw.
This avoids a probabilistic independence axiom. -/
theorem product_bound (z : Fin t → CDir p) (hz : LinearIndependent (ZMod 2) z)
    (B : CDir p → Finset R) (D : ℕ)
    (hB : ∀ i, (B i).card * D ≤ Fintype.card R) :
    (univ.filter (fun d : Draw p R => ∀ i, d (z i) ∈ B (z i))).card * D^t ≤
      Fintype.card (Draw p R) := by
  classical
  let S := univ.filter (fun d : Draw p R => ∀ i, d (z i) ∈ B (z i))
  choose lift hlift using offsetLift (R := R) z hz
  let f : S × (Fin t → R) → Draw p R × ((i : Fin t) → ↥(B (z i))) :=
    fun a => (a.1.val + lift a.2,fun i =>
      ⟨a.1.val (z i),(mem_filter.mp a.1.property).2 i⟩)
  have hf : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have he : a.val + lift x = b.val + lift y := congrArg Prod.fst h
    have hxy : x = y := by
      funext i
      have hi : a.val (z i) = b.val (z i) :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd h) i)
      have hi' := LinearMap.congr_fun he (z i)
      rw [LinearMap.add_apply, LinearMap.add_apply, hlift, hlift, hi] at hi'
      exact add_left_cancel hi'
    subst y
    exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,
      Fintype.card_fin, Fintype.card_pi] at hc
  simp only [Fintype.card_coe] at hc
  have hprod : (∏ i, (B (z i)).card) * D^t ≤ (Fintype.card R)^t := by
    simpa [Finset.prod_mul_distrib] using
      (Finset.prod_le_prod' (s := univ) (f := fun i => (B (z i)).card * D)
        (g := fun _ => Fintype.card R) (fun i _ => hB (z i)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (Fintype.card R)^t from pow_pos Fintype.card_pos _)
  change S.card * D^t * _ ≤ _
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ hc).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hprod)

end
end GP.Nonlinear.Amplify

namespace GP.Nonlinear.Amplify
open Finset
noncomputable section
variable {p t : ℕ} {R J : Type*} [AddCommGroup R] [Module (ZMod 2) R]
  [DecidableEq R] [Fintype R] [Fintype (Draw p R)] [Fintype J]

def heavy (B : J → CDir p → Finset R) (d : Draw p R) (j : J) : Finset (CDir p) :=
  univ.filter fun z => d z ∈ B j z

/-- After a union over arbitrary guesses, the same draw works for every guess. -/
theorem uniform_offset_bound (ht : t + 14 ≤ p)
    (B : J → CDir p → Finset R) (D : ℕ)
    (hB : ∀ j z, (B j z).card * D ≤ Fintype.card R) :
    (univ.filter (fun d : Draw p R =>
      ∃ j, Fintype.card (CDir p) < 12000 * (heavy B d j).card)).card * D^t ≤
      Fintype.card J * 2^(p*t) * Fintype.card (Draw p R) := by
  classical
  let T := J × (Fin t → CDir p)
  let A := fun w : T => if LinearIndependent (ZMod 2) w.2 then
    univ.filter fun d : Draw p R => ∀ i, d (w.2 i) ∈ B w.1 (w.2 i) else ∅
  have each : ∀ w, (A w).card * D^t ≤ Fintype.card (Draw p R) := by
    intro w
    dsimp only [A]
    split
    · rename_i hw
      exact product_bound _ hw _ _ (hB w.1)
    · simp
  have hsub : (univ.filter (fun d : Draw p R =>
      ∃ j, Fintype.card (CDir p) < 12000 * (heavy B d j).card)) ⊆ univ.biUnion A := by
    intro d hd
    obtain ⟨j,hj⟩ := (mem_filter.mp hd).2
    obtain ⟨z,hz,hm⟩ := large_independent (heavy B d j) ht hj
    refine mem_biUnion.mpr ⟨(j,z),mem_univ _,?_⟩
    dsimp only [A]
    rw [if_pos hz]
    exact mem_filter.mpr ⟨mem_univ _,fun i => (mem_filter.mp (hm i)).2⟩
  apply (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans
  rw [sum_mul]
  apply (sum_le_sum (fun w _ => each w)).trans
  simp [T, CDir, ZMod.card, pow_mul]

omit [AddCommGroup R] [Module (ZMod 2) R] [DecidableEq R] in
/-- A one-offset moment controls the size of its exceptional set. -/
theorem moment_bad {s d : ℕ} (K : R → ℝ)
    (hu : (∑ r, |K r| ^ s) * 2^(d+8*s) ≤ Fintype.card R) :
    (univ.filter (fun r => 1/256 ≤ |K r|)).card * 2^d ≤ Fintype.card R := by
  classical
  let E := univ.filter (fun r => 1/256 ≤ |K r|)
  have hv : (E.card : ℝ) * 2^d ≤ (∑ r, |K r| ^ s) * 2^(d+8*s) := by
    calc
      _ = ∑ _r ∈ E, (2:ℝ)^d := by simp
      _ ≤ ∑ r ∈ E, |K r| ^ s * 2^(d+8*s) := by
        apply sum_le_sum
        intro r hr
        have hkr := (mem_filter.mp hr).2
        have h2 : 1 ≤ |K r| * (2:ℝ)^8 := by linarith
        have h3 := one_le_pow₀ h2 (n := s)
        rw [mul_pow] at h3
        rw [pow_add, pow_mul (2:ℝ) 8 s, mul_comm ((2:ℝ)^d), ← mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h3
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (subset_univ E) fun _ _ _ => by positivity)
          (by positivity)
  exact_mod_cast hv.trans hu

end
end GP.Nonlinear.Amplify
