import NL.Spectral
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Sqrt

/-! Concrete binary Walsh correlations for arbitrary phase functions. -/
open scoped BigOperators
namespace GP.Nonlinear
noncomputable section

def walSign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

lemma walSign_zero : walSign 0 = 1 := by simp [walSign]

lemma walSign_add (x y : ZMod 2) : walSign (x+y) = walSign x * walSign y := by
  have hw : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hw x with rfl|rfl <;> rcases hw y with rfl|rfl <;>
    simp only [zero_add, add_zero, show (1:ZMod 2) + 1 = 0 by decide] <;> norm_num [walSign]

/-- Binary pairing with a trivial left radical. -/
structure BinaryChar (V : Type*) [AddCommGroup V] where
  dot : V → V → ZMod 2
  add_l : ∀ x z y, dot (x+z) y = dot x y + dot z y
  add_r : ∀ x y z, dot x (y+z) = dot x y + dot x z
  zero_l : ∀ y, dot 0 y = 0
  zero_r : ∀ x, dot x 0 = 0
  sep : ∀ x, x ≠ 0 → ∃ y, dot x y ≠ 0
  two : ∀ x : V, x + x = 0

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

def BinaryChar.join (X : BinaryChar V) (Y : BinaryChar W) : BinaryChar (V × W) where
  dot x y := X.dot x.1 y.1 + Y.dot x.2 y.2
  add_l x y z := by simp only [Prod.fst_add, Prod.snd_add, X.add_l, Y.add_l]; abel
  add_r x y z := by simp only [Prod.fst_add, Prod.snd_add, X.add_r, Y.add_r]; abel
  zero_l y := by simp [X.zero_l, Y.zero_l]
  zero_r x := by simp [X.zero_r, Y.zero_r]
  sep x hx := by
    by_cases h : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h h2)
      obtain ⟨w,hw⟩ := Y.sep x.2 h2
      exact ⟨(0,w), by simpa [X.zero_r] using hw⟩
    · obtain ⟨v,hv⟩ := X.sep x.1 h
      exact ⟨(v,0), by simpa [Y.zero_r] using hv⟩
  two x := Prod.ext (X.two x.1) (Y.two x.2)

def binChar (n : ℕ) : BinaryChar (Fin n → ZMod 2) where
  dot x y := ∑ i, x i * y i
  add_l x y z := by simp [add_mul, Finset.sum_add_distrib]
  add_r x y z := by simp [mul_add, Finset.sum_add_distrib]
  zero_l y := by simp
  zero_r x := by simp
  sep x hx := by
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra he
      exact hx (funext fun j => by by_contra hn; exact he ⟨j,hn⟩)
    refine ⟨fun i => if i=j then 1 else 0, ?_⟩
    simpa [mul_ite] using hj
  two x := funext fun i => show x i + x i = 0 from (show ∀ x : ZMod 2, x + x = 0 by decide) _

def BinaryChar.eval (X : BinaryChar V) (x y : V) := walSign (X.dot x y)

lemma BinaryChar.eval_add_l (X : BinaryChar V) (x z y : V) :
    X.eval (x+z) y = X.eval x y * X.eval z y := by
  simp only [eval, X.add_l, walSign_add]

lemma BinaryChar.eval_add_r (X : BinaryChar V) (x y z : V) :
    X.eval x (y+z) = X.eval x y * X.eval x z := by
  simp only [eval, X.add_r, walSign_add]

variable [Fintype V]

lemma BinaryChar.orth (X : BinaryChar V) (x : V) (hx : x ≠ 0) :
    ∑ y, X.eval x y = 0 := by
  obtain ⟨d,hd⟩ := X.sep x hx
  have e : X.eval x d = -1 := by simp [eval, walSign, hd]
  have h : (∑ y, X.eval x (y+d)) = ∑ y, X.eval x y :=
    Fintype.sum_equiv (Equiv.addRight d) _ _ (fun _ => rfl)
  simp only [X.eval_add_r, e, ← Finset.sum_mul] at h
  linarith

lemma BinaryChar.gram [DecidableEq V] (X : BinaryChar V) (x z : V) :
    ∑ y, X.eval x y * X.eval z y = if x=z then (Fintype.card V : ℝ) else 0 := by
  simp only [← X.eval_add_l]
  split
  · rename_i hx
    subst z
    simp [X.two, eval, X.zero_l, walSign_zero]
  · rename_i hx
    apply X.orth
    intro hz
    apply hx
    calc
      x = (x + z) + z := by rw [add_assoc, X.two, add_zero]
      _ = z := by rw [hz, zero_add]

/-- Unnormalized transform, before squaring. -/
def walRaw (X : BinaryChar V) (f : V → ℝ) (y : V) := ∑ x, f x * X.eval x y

def spectralDensity (X : BinaryChar V) (F : V → ZMod 2) (y : V) :=
  (walRaw X (fun x => walSign (F x)) y)^2 / (Fintype.card V : ℝ)

def rawDeriv (F : V → ZMod 2) (h : V) := ∑ x, walSign (F (x+h) + F x)

def derivSum (F : V → ZMod 2) (h : V) := rawDeriv F h / Real.sqrt (Fintype.card V : ℝ)

def offDeriv [DecidableEq V] (F : V → ZMod 2) (h : V) :=
  if h = 0 then 0 else derivSum F h

def offCorrelation [DecidableEq V] (F G : V → ZMod 2) (h : V) := offDeriv F h * offDeriv G h

lemma walRaw_sq (X : BinaryChar V) (F : V → ZMod 2) (y : V) :
    (walRaw X (fun x => walSign (F x)) y)^2 = walRaw X (rawDeriv F) y := by
  unfold walRaw rawDeriv
  rw [sq, Fintype.sum_mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun h x => walSign (F (x+h)+F x) * X.eval h y)]
  apply Fintype.sum_congr
  intro x
  symm
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro h
  change _ = walSign (F x) * X.eval x y * (walSign (F (x+h)) * X.eval (x+h) y)
  rw [walSign_add, ← mul_assoc, mul_assoc, X.eval_add_l]
  have e : X.eval x y * X.eval x y = 1 := by
    rw [← X.eval_add_l, X.two, BinaryChar.eval, X.zero_l, walSign_zero]
  calc
    _ = walSign (F (x+h))*walSign (F x)*X.eval h y * (X.eval x y*X.eval x y) := by rw [e]; ring
    _ = _ := by ring

lemma walRaw_pair (X : BinaryChar V) (f g : V → ℝ) :
    (∑ y, walRaw X f y * walRaw X g y) =
      (Fintype.card V : ℝ) * ∑ x, f x * g x := by
  classical
  simp only [walRaw, Fintype.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Fintype.sum_congr
  intro x
  rw [Finset.sum_comm]
  have transform : ∀ z, (∑ y, f x * X.eval x y * (g z * X.eval z y)) =
      if x=z then (Fintype.card V : ℝ) * (f x * g z) else 0 := by
    intro z
    calc
      _ = (∑ y, X.eval x y * X.eval z y) * (f x * g z) := by
        rw [Finset.sum_mul]
        exact Fintype.sum_congr _ _ (fun y => by ring)
      _ = _ := by rw [X.gram]; split <;> simp
  simp_rw [transform]
  simp


lemma spectralDensity_nonneg (X : BinaryChar V) (F : V → ZMod 2) (y : V) :
    0 ≤ spectralDensity X F y := by
  unfold spectralDensity
  positivity

lemma spectralDensity_normalized (X : BinaryChar V) (F : V → ZMod 2) :
    uavg (spectralDensity X F) = 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ x, walSign (F x) * walSign (F x) = 1 := fun x => by
    rw [← walSign_add, (show ∀ z : ZMod 2, z+z=0 by decide) _, walSign_zero]
  simp only [uavg, spectralDensity, sq, div_eq_mul_inv, ← Finset.sum_mul, walRaw_pair, e,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [mul_assoc, ← mul_inv, mul_inv_cancel₀ (mul_ne_zero hn hn)]

lemma spectral_pair (X : BinaryChar V) (F G : V → ZMod 2) :
    uavg (fun y => spectralDensity X F y * spectralDensity X G y) =
    uavg (fun h => derivSum F h * derivSum G h) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (0:ℝ) ≤ Fintype.card V := by positivity
  simp only [uavg, spectralDensity, derivSum, walRaw_sq, ← mul_div_mul_comm,
    Real.mul_self_sqrt hp]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, walRaw_pair]
  rw [mul_inv, mul_comm _ (∑ i, _), mul_assoc (∑ i, _), ← mul_assoc _ (Fintype.card V : ℝ)⁻¹,
      mul_inv_cancel₀ hn, one_mul]

lemma derivSum_origin (F G : V → ZMod 2) :
    derivSum F 0 * derivSum G 0 = (Fintype.card V : ℝ) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (0:ℝ) ≤ Fintype.card V := by positivity
  simp only [derivSum, rawDeriv, ← mul_div_mul_comm, Real.mul_self_sqrt hp,
      add_zero, (show ∀ z : ZMod 2, z + z = 0 by decide), walSign_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_div_cancel_right₀ _ hn]

theorem off_parseval [DecidableEq V] (X : BinaryChar V) (F G : V → ZMod 2) :
    uavg (offCorrelation F G) =
    uavg (fun y => spectralDensity X F y * spectralDensity X G y) - 1 := by
  rw [spectral_pair]
  have h : offCorrelation F G = fun h =>
      derivSum F h * derivSum G h - (if h = 0 then (Fintype.card V : ℝ) else 0) := by
    funext h
    by_cases he : h = 0
    · subst h; simp only [offCorrelation, offDeriv, if_true, derivSum_origin,
        sub_self, zero_mul]
    · simp [offCorrelation, offDeriv, he]
  rw [h, uavg_sub]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uavg, hn]

lemma off_pair_fourth [DecidableEq V] (F G : V → ZMod 2)
    (hF : uavg (fun i => (offDeriv F i)^4) ≤ 600)
    (hG : uavg (fun i => (offDeriv G i)^4) ≤ 600) :
    uavg (fun i => offCorrelation F G i ^ 2) ≤ 600 := by
  have h : uavg (fun i => offCorrelation F G i ^ 2) ≤
      uavg (fun i => ((offDeriv F i)^4 + (offDeriv G i)^4) / 2) := by
    apply uavg_mono
    intro i
    unfold offCorrelation
    nlinarith only [sq_nonneg ((offDeriv F i)^2 - (offDeriv G i)^2)]
  rw [uavg_div, uavg_add] at h
  linarith only [hF,hG,h]

abbrev WalshPoint (n p : ℕ) :=
  ((Fin n → ZMod 2) × (Fin p → ZMod 2)) × (Fin p → ZMod 2)

variable {n p : ℕ}

def productChar (n p : ℕ) : BinaryChar (WalshPoint n p) :=
  ((binChar n).join (binChar p)).join (binChar p)

def cubicWalsh (F : WalshPoint n p → ZMod 2) : WalshPoint n p → ℝ :=
  spectralDensity (productChar n p) F

theorem cubic_parseval (F G : WalshPoint n p → ZMod 2) :
    uavg (offCorrelation F G) =
    uavg (fun y => cubicWalsh F y * cubicWalsh G y) - 1 :=
  off_parseval (productChar n p) F G

theorem cubicWalsh_nonneg (F : WalshPoint n p → ZMod 2) (y : WalshPoint n p) :
    0 ≤ cubicWalsh F y := spectralDensity_nonneg _ _ _

theorem cubicWalsh_normalized (F : WalshPoint n p → ZMod 2) :
    uavg (cubicWalsh F) = 1 := spectralDensity_normalized _ _

end
end GP.Nonlinear

