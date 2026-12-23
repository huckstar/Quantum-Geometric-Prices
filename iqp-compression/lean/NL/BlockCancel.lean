import NL.BlockPhase

/-! Cancellation for each high-dimensional containment contribution. -/
namespace GP.Nonlinear
open Module LinearMap Finset
open scoped Classical
noncomputable section
local notation "k" => ZMod 2
variable {n s p : ℕ}

theorem character_products {β : Type*} [Fintype β] [AddCommGroup β] [Module k β]
    (q : β → k) {W : Weight n p} (hW : WeightExpansion W)
    (u : Fin s → CDir p) (Z : Slot s → β →ₗ[k] CDir n)
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hr : ∀ L : β →ₗ[k] k, |∑ x, walSign (q x + L x)| * R ≤ B)
    (S : Finset (Slot s)) (L : β →ₗ[k] k) :
    |∑ x : β, (∏ t ∈ S, W (u t.1) (Z t x)) * walSign (q x + L x)| * R ≤
      ((2:ℝ)^p)^S.card * B := by
  induction S using Finset.induction_on generalizing L with
  | empty => simpa using hr L
  | @insert t S ht ih =>
    obtain ⟨c, l, hc, hw⟩ := hW (u t.1)
    let U (x : β) := ∏ t ∈ S, W (u t.1) (Z t x)
    let Y (a : CDir (2*p)) := L + (l a).comp (Z t)
    let H (a : CDir (2*p)) := ∑ x, U x * walSign (q x + Y a x)
    have he : (∑ x : β, (∏ r ∈ insert t S, W (u r.1) (Z r x)) * walSign (q x + L x)) =
        ∑ a, c a * H a := by
      simp only [prod_insert ht, hw, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      unfold H
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      simp only [Y,LinearMap.add_apply,LinearMap.comp_apply,← add_assoc,walSign_add,U]
      ring
    rw [he, card_insert_of_not_mem ht, pow_succ']
    calc
      _ ≤ (∑ a, |c a * H a|) * R :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hR
      _ = ∑ a, |c a| * (|H a| * R) := by simp only [sum_mul,abs_mul,mul_assoc]
      _ ≤ ∑ a, |c a| * (((2:ℝ)^p)^S.card * B) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (Y a)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul,mul_assoc]
        exact mul_le_mul_of_nonneg_right hc (by positivity)

variable {V : Submodule k (Slot s → k)} {M : Core n p} {A : Draw k (Fin p) (Fin n)}
    {P : PairQ n} {D E : Fin n → Fin n → k} {W : Weight n p}

theorem row_rank_cancel (hM : CorePolar M A) (hP : PairPolar P E D)
    (hV : Isotropic V) (u : Fin s → CDir p) (hW : WeightExpansion W)
    (hr : 60*p*s ≤ finrank k (range (polarBlock V u A D))) :
    |∑ X : Fin n → V, rowIntegrand M P W u (fun i => (X i).val)| * 2^(28*p*s) ≤
       (2:ℝ)^(n*s) := by
  let q : (Fin n → V) → k := restrictedPhase M P u
  let T := stackDual.comp (polarBlock V u A D)
  have hT : 2*(30*p*s) ≤ finrank k (range T) := by
    unfold T
    rw [rank_stack]
    linarith
  have hu : ∀ L : (Fin n → V) →ₗ[k] k, |∑ x, walSign (q x + L x)| * 2^(30*p*s) ≤
      (2:ℝ)^(n*s) := by
    intro L
    have hg : ∀ x y, q (x+y)+L (x+y) - (q x+L x) - (q y+L y) + (q 0+L 0) = T x y := by
      intro x y
      change _ = stackDual (polarBlock V u A D x) y
      rw [map_add,map_zero,← restrictedPhase_polar hM hP hV u x y]
      unfold q
      ring
    apply (SpectralGauss.rank_bound (fun x => q x+L x) T hg hT).trans
    rw [Fintype.card_fun,Module.card_eq_pow_finrank (K:=k) (V:=V),ZMod.card,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hV.dim_le
  have h := character_products q hW u (fun t => slotVec (V:=V) t)
    ((2:ℝ)^(n*s)) (2^(30*p*s)) (by positivity) (by positivity) hu univ 0
  simp only [LinearMap.zero_apply,add_zero,card_univ,Slot,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,← pow_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(p * (s * 2)))
  rw [mul_comm _ (|_| * _), mul_assoc, ← pow_add,
    show 28*p*s + p*(s*2) = 30*p*s by ring]
  exact h

theorem goodCore_of_rank (hM : CorePolar M A)
    (h : ∀ (u : Fin s → CDir p) (V : Submodule k (Slot s → k))
      (D : Fin n → Fin n → k), 100 * p ≤ finrank k (range (rowLinear D)) →
      99 * s ≤ 100 * finrank k (range (combineLabels u)) → Isotropic V →
      99 * s ≤ 100 * finrank k V → 60*p*s ≤ finrank k (range (polarBlock V u A D))) :
    GoodCore M s := by
  intro P W u V E D hP hD hW hu hV hd
  exact row_rank_cancel hM hP hV u hW (h u V D hD hu hV hd)

end
end GP.Nonlinear
