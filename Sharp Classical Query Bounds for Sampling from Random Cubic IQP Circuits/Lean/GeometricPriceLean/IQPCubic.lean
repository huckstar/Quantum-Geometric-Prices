import Mathlib.Algebra.BigOperators.Field
import GeometricPriceLean.IQPPaths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Random cubic phases and the Walsh transform on the Boolean cube. -/
namespace GP.Cubic
open Finset Module GP.Adaptive GP.Paths
noncomputable section

abbrev Site (m : ℕ) := Fin m → Bit
abbrev Triple (m : ℕ) := {s : Finset (Fin m) // s.card = 3}
abbrev Tape (m : ℕ) := Triple m → Bit

variable {m n : ℕ}

theorem site_card : Fintype.card (Site m) = 2 ^ m := by
  simp [Site, Fintype.card_fun, Bit, ZMod.card]

theorem triple_card : Fintype.card (Triple m) = m.choose 3 := by
  simp [Triple, Fintype.card_finset_len]

def row {ι : Type} [Fintype ι] (a : ι → Bit) : Dual Bit (ι → Bit) where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem row_eval {ι : Type} [Fintype ι] (a x : ι → Bit) :
    row a x = ∑ i, a i * x i := rfl

theorem row_single {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → Bit) (i : ι) :
    row a (Pi.single i 1) = a i := by
  simp [row_eval, Pi.single_apply]

theorem row_add {ι : Type} [Fintype ι] (a b : ι → Bit) :
    row (a+b) = row a + row b := by
  ext x
  simp [row_eval, add_mul, sum_add_distrib]

theorem row_zero {ι : Type} [Fintype ι] (a : ι → Bit) : row a = 0 ↔ a = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext i
    rw [← row_single a i, h]; rfl
  · ext x; simp [h, row_eval]

theorem sign_sum {E : Type} [AddCommGroup E] [Module Bit E] [Fintype E]
    (φ : Dual Bit E) (hn : φ ≠ 0) : ∑ x : E, paritySign (φ x) = 0 := by
  obtain ⟨d,hd⟩ : ∃ d, φ d ≠ 0 := by
    by_contra! h
    exact hn (LinearMap.ext h)
  have he := Equiv.sum_comp (Equiv.addRight d) (fun x => paritySign (φ x))
  simp only [Equiv.coe_addRight, map_add, paritySign_flip _ _ hd, sum_neg_distrib] at he
  linarith only [he]

def cube (x : Site m) (t : Triple m) : Bit := ∏ i ∈ t.val, x i

def walsh (x y : Site m) : ℝ := paritySign (row x y) / Real.sqrt (Fintype.card (Site m))

theorem walsh_inner (x z : Site m) :
    ∑ y, walsh x y * walsh z y = if x = z then 1 else 0 := by
  have hn : (0:ℝ) < Fintype.card (Site m) := by positivity
  simp only [walsh, div_mul_div_comm, ← sign_add, ← LinearMap.add_apply,
    ← row_add, ← Finset.sum_div, ← sq, Real.sq_sqrt hn.le]
  by_cases h : x = z
  · subst z
    have hx : x+x = (0 : Site m) := by
      ext i
      change (x i + x i : Bit) = 0
      rw [← two_mul, show (2:Bit) = 0 by decide, zero_mul]
    rw [(row_zero _).mpr hx]
    simp [paritySign, hn.ne']
  · have hz : x+z ≠ (0 : Site m) := by
      intro hk
      apply h
      have he : z+z = (0 : Site m) := by
        ext i
        change (z i + z i : Bit) = 0
        rw [← two_mul, show (2:Bit) = 0 by decide, zero_mul]
      exact add_right_cancel (hk.trans he.symm)
    rw [sign_sum _ (mt (row_zero _).mp hz), if_neg h, zero_div]

theorem parseval (g : Site m → ℝ) :
    ∑ y, (∑ x, walsh x y * g x)^2 = ∑ x, g x^2 := by
  simp only [pow_two, sum_mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  have e (z : Site m) : (∑ y, walsh x y * g x * (walsh z y * g z)) =
      (if x = z then 1 else 0) * (g x * g z) := by
    rw [← walsh_inner, Finset.sum_mul]
    exact sum_congr rfl (fun y _ => by ring)
  simp [e]

/-- A normalized phase layer may use any fixed public sign pattern. -/
def layer {E : Type} [AddCommGroup E] [Module Bit E]
    (access : E →ₗ[Bit] Tape m) (b : Site m → Bit) : Layer E (Site m) where
  mat y x := walsh x y * paritySign (b x)
  phase x := (row (cube x)).comp access

theorem conserve {E : Type} [AddCommGroup E] [Module Bit E]
    (X : E) (access : E →ₗ[Bit] Tape m) (b : Site m → Bit) (g : Site m → ℝ) :
    ∑ y, (∑ x, (layer access b).mat y x * paritySign ((layer access b).phase x X) * g x)^2 =
    ∑ x, g x ^ 2 := by
  simp only [layer, mul_assoc]
  rw [parseval]
  simp only [mul_pow, sign_sq, one_mul]

abbrev Input (m n : ℕ) := Fin n → Tape m

/-- Layers are visited from the final Walsh transform back to the initial one. -/
def layers (b : Fin n → Site m → Bit) (indices : List (Fin n)) :=
  indices.map (fun i => layer (LinearMap.proj (φ := fun _ : Fin n => Tape m) i) (b i))

def score (b : Fin n → Site m → Bit) (X : Input m n) (y : Site m) :=
  run (fun _ => 1) X (layers b (List.finRange n).reverse) y

def prob (b : Fin n → Site m → Bit) (X : Input m n) (y : Site m) :=
  (score b X y)^2 / Fintype.card (Site m)

/-- Normalization for every tape, including repeated indices and arbitrary fixed phases. -/
theorem scaled_norm (b : Fin n → Site m → Bit) (X : Input m n) (is : List (Fin n)) :
    ∑ y, (run (fun _ => 1) X (layers b is) y)^2 = (Fintype.card (Site m) : ℝ) := by
  induction is with
  | nil => simp [layers, run]
  | cons i is ih =>
    unfold layers at *
    rw [List.map_cons]
    simp only [run]
    rw [conserve]
    exact ih

theorem prob_normalized (b : Fin n → Site m → Bit) (X : Input m n) :
    (∀ y, 0 ≤ prob b X y) ∧ ∑ y, prob b X y = 1 := by
  refine ⟨fun y => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _), ?_⟩
  unfold prob score
  rw [← sum_div, scaled_norm, div_self (by positivity)]

end
end GP.Cubic
