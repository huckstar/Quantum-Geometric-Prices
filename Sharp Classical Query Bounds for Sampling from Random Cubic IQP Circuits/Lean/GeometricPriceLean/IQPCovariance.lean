import GeometricPriceLean.IQPFixed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Correlation bound for even tests on a pair of noisy Boolean cubes

The conditional expectation uses independent sign pairs with common
correlation ρ. Splitting a test into its even and odd parts in one bit
gives a direct proof without assuming any spectral expansion. A final
limit lemma isolates the distributional convergence needed to apply the
bound to a bivariate normal pair.
-/

namespace GP.Covariance
open Filter
noncomputable section

/-- A vector of n independently sampled signs. -/
def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

def flip : {n : ℕ} → Cube n → Cube n
  | 0, _ => ()
  | _+1, (b, x) => (!b, flip x)

/-- Uniform mean over the first sign vector. -/
def avg : {n : ℕ} → (Cube n → ℝ) → ℝ
  | 0, f => f ()
  | _+1, f => (avg (fun x => f (true,x)) + avg (fun x => f (false,x))) / 2

/-- Conditional mean on the second vector when the first is x.
Each sign is copied with probability (1+ρ)/2 and flipped otherwise. -/
def noise (ρ : ℝ) : {n : ℕ} → (Cube n → ℝ) → Cube n → ℝ
  | 0, f, _ => f ()
  | _+1, f, (b, x) => (1+ρ)/2 * noise ρ (fun y => f (b,y)) x +
    (1-ρ)/2 * noise ρ (fun y => f (!b,y)) x

variable {n : ℕ}

def pair (ρ : ℝ) (f : Cube n → ℝ) := avg (fun x => f x * noise ρ f x)
def second (f : Cube n → ℝ) := avg (fun x => (f x)^2)
def plus (f : Cube (n+1) → ℝ) (x : Cube n) := (f (true,x) + f (false,x))/2
def minus (f : Cube (n+1) → ℝ) (x : Cube n) := (f (true,x) - f (false,x))/2

theorem avg_const (n : ℕ) (a : ℝ) : avg (n := n) (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg, ih]; ring

theorem avg_linear (f g : Cube n → ℝ) (a b : ℝ) :
    avg (fun x => a * f x + b * g x) = a * avg f + b * avg g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [avg, ih]
    ring

theorem avg_add (f g : Cube n → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simpa only [one_mul] using avg_linear f g 1 1

theorem avg_flip (f : Cube n → ℝ) : avg (fun x => f (flip x)) = avg f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avg, avg]
    have h1 := ih (fun x => f (true,x))
    have h2 := ih (fun x => f (false,x))
    simp only [flip, Bool.not_true, Bool.not_false, h1, h2]
    ring

theorem noise_linear (ρ : ℝ) (f g : Cube n → ℝ) (a b : ℝ) (x : Cube n) :
    noise ρ (fun y => a * f y + b * g y) x = a * noise ρ f x + b * noise ρ g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b₀, x⟩ := x
    simp only [noise, ih]
    ring

theorem avg_div (f : Cube n → ℝ) : avg (fun x => f x / 2) = avg f / 2 := by
  simpa only [div_eq_inv_mul, zero_mul, add_zero] using avg_linear f f (2⁻¹) 0

theorem avg_plus (f : Cube (n+1) → ℝ) : avg (plus f) = avg f := by
  unfold plus
  rw [avg_div, avg_add, avg]

theorem avg_minus (f : Cube (n+1) → ℝ) :
    avg (minus f) = (avg (fun x => f (true,x)) - avg (fun x => f (false,x)))/2 := by
  have ht := avg_linear (fun x => f (true,x)) (fun x => f (false,x)) 1 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at ht
  unfold minus
  rw [avg_div, ht]

theorem avg_minus_zero (f : Cube (n+1) → ℝ) (he : ∀ x, f (flip x) = f x) :
    avg (minus f) = 0 := by
  have hf := avg_flip (fun x : Cube n => f (true,x))
  have he' (x : Cube n) : f (true, flip x) = f (false,x) := he (false,x)
  simp_rw [he'] at hf
  rw [avg_minus, hf, sub_self, zero_div]

theorem plus_flip (f : Cube (n+1) → ℝ) (he : ∀ x, f (flip x) = f x) (x : Cube n) :
    plus f (flip x) = plus f x := by
  have ha : f (true, flip x) = f (false,x) := he (false,x)
  have hb : f (false, flip x) = f (true,x) := he (true,x)
  rw [plus, plus, ha, hb, add_comm]

theorem second_split (f : Cube (n+1) → ℝ) : second f = second (plus f) + second (minus f) := by
  unfold second
  rw [avg, ← avg_add, ← avg_add, ← avg_div]
  apply congrArg avg
  funext x
  unfold plus minus
  ring

theorem pair_split (ρ : ℝ) (f : Cube (n+1) → ℝ) :
    pair ρ f = pair ρ (plus f) + ρ * pair ρ (minus f) := by
  unfold pair
  rw [avg, ← avg_add, ← avg_div, ← one_mul (avg (fun x => plus f x * _)),
    ← avg_linear]
  apply congrArg avg
  funext x
  have h₁ : noise ρ (plus f) x = (1/2) * noise ρ (fun y => f (true,y)) x +
      (1/2) * noise ρ (fun y => f (false,y)) x := by
    rw [← noise_linear]
    congr 1
    funext y
    unfold plus
    ring
  have h₂ : noise ρ (minus f) x = (1/2) * noise ρ (fun y => f (true,y)) x +
      (-1/2) * noise ρ (fun y => f (false,y)) x := by
    rw [← noise_linear]
    congr 1
    funext y
    unfold minus
    ring
  rw [h₁, h₂]
  simp only [noise, Bool.not_true, Bool.not_false, plus, minus]
  ring

theorem contraction {ρ : ℝ} (hr : |ρ| ≤ 1) (f : Cube n → ℝ) :
    |pair ρ f| ≤ second f := by
  induction n with
  | zero =>
    change |f () * f ()| ≤ f () ^ 2
    rw [← sq, abs_of_nonneg (sq_nonneg _)]
  | succ n ih =>
    rw [pair_split, second_split]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (ih _) ((mul_le_of_le_one_left (abs_nonneg _) hr).trans (ih _))

theorem centered_contraction {ρ : ℝ} (hr : |ρ| ≤ 1) (f : Cube n → ℝ) (hc : avg f = 0) :
    |pair ρ f| ≤ |ρ| * second f := by
  induction n with
  | zero =>
    change f () = 0 at hc
    change |f () * f ()| ≤ |ρ| * f () ^ 2
    simp [hc]
  | succ n ih =>
    rw [pair_split, second_split, mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (ih _ ((avg_plus f).trans hc))
      (mul_le_mul_of_nonneg_left (contraction hr _) (abs_nonneg _))

/-- The mean-zero and simultaneous-complement conditions remove the
constant and linear terms. This is the squared-correlation estimate
for every even test, not just an interval indicator. -/
theorem even_contraction {ρ : ℝ} (hr : |ρ| ≤ 1) (f : Cube n → ℝ) (hc : avg f = 0)
    (he : ∀ x, f (flip x) = f x) :
    |pair ρ f| ≤ ρ^2 * second f := by
  induction n with
  | zero =>
    change f () = 0 at hc
    change |f () * f ()| ≤ ρ^2 * f () ^ 2
    simp [hc]
  | succ n ih =>
    rw [pair_split, second_split, mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    apply add_le_add (ih _ ((avg_plus f).trans hc) (plus_flip f he))
    have h := mul_le_mul_of_nonneg_left
      (centered_contraction hr (minus f) (avg_minus_zero f he)) (abs_nonneg ρ)
    rwa [← mul_assoc, ← sq, sq_abs] at h

/-- A centered indicator has second moment p(1−p), where p is the
actual finite-cube probability. -/
theorem indicator_variance (f : Cube n → ℝ) (hi : ∀ x, f x ^ 2 = f x) :
    second (fun x => f x - avg f) = avg f * (1 - avg f) := by
  have heq : (fun x => (f x - avg f)^2) =
      (fun x => (1 - 2 * avg f) * f x + (avg f)^2 * (1 : ℝ)) := by
    funext x
    linarith only [hi x]
  unfold second
  rw [heq, avg_linear (g := fun _ => 1), avg_const]
  ring

theorem centered_avg (f : Cube n → ℝ) : avg (fun x => f x - avg f) = 0 := by
  have ht := avg_linear f (fun _ => avg f) 1 (-1)
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, avg_const, sub_self] using ht

def covariance (ρ : ℝ) (f : Cube n → ℝ) := pair ρ (fun x => f x - avg f)

theorem even_indicator {ρ : ℝ} (hr : |ρ| ≤ 1) (f : Cube n → ℝ)
    (hi : ∀ x, f x ^ 2 = f x) (he : ∀ x, f (flip x) = f x) :
    covariance ρ f ≤ avg f * (1 - avg f) * ρ^2 := by
  have h := even_contraction hr _ (centered_avg f) (fun x => by simp only [he])
  rw [indicator_variance f hi, mul_comm] at h
  exact (le_abs_self _).trans h

theorem noise_const (ρ c : ℝ) (x : Cube n) : noise ρ (fun _ => c) x = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, x⟩ := x
    rw [noise, ih]
    ring

theorem avg_noise (ρ : ℝ) (f : Cube n → ℝ) : avg (noise ρ f) = avg f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [avg, avg]
    simp only [noise, Bool.not_false, Bool.not_true, avg_linear, ih]
    ring

/-- Convert from the centered definition to the actual joint
acceptance of the two tests minus the product of their marginals. -/
theorem covariance_eq (ρ : ℝ) (f : Cube n → ℝ) :
    covariance ρ f = pair ρ f - (avg f)^2 := by
  have hs (x : Cube n) :
      noise ρ (fun y => f y - avg f) x = noise ρ f x - avg f := by
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, noise_const] using
      noise_linear ρ f (fun _ => avg f) 1 (-1) x
  have heq : (fun x => (f x - avg f) * (noise ρ f x - avg f)) =
      (fun x => (f x * noise ρ f x + ((-avg f) * f x + (-avg f) * noise ρ f x)) +
        (avg f)^2) := by funext x; ring
  unfold covariance pair
  simp_rw [hs]
  rw [heq, avg_add, avg_add, avg_linear, avg_noise, avg_const]
  ring

/-- Sum of n signs before scaling. -/
def signSum : {n : ℕ} → Cube n → ℝ
  | 0, _ => 0
  | _+1, (b, x) => (if b then 1 else -1) + signSum x

theorem signSum_flip (x : Cube n) : signSum (flip x) = -signSum x := by
  induction n with
  | zero => simp [flip, signSum]
  | succ n ih =>
    obtain ⟨b, x⟩ := x
    cases b <;> simp [flip, signSum, ih] <;> ring

def band (n : ℕ) (x : Cube n) : ℝ := if |signSum x| ≤ Real.sqrt n then 1 else 0

theorem band_bound {ρ : ℝ} (hr : |ρ| ≤ 1) (n : ℕ) :
    pair ρ (band n) - (avg (band n))^2 ≤ avg (band n) * (1 - avg (band n)) * ρ^2 := by
  rw [← covariance_eq]
  apply even_indicator hr
  · intro x
    unfold band
    split <;> simp
  · intro x
    simp only [band, signSum_flip, abs_neg]

/-- For any limiting marginal and joint band probabilities, the same
covariance bound holds. Identifying the limits with Gaussian probabilities
requires the one- and two-dimensional central limit theorems. -/
theorem limiting_band_bound {p joint ρ : ℝ} (hr : |ρ| ≤ 1)
    (hm : Tendsto (fun n => avg (band n)) atTop (nhds p))
    (hj : Tendsto (fun n => pair ρ (band n)) atTop (nhds joint)) :
    joint - p^2 ≤ p * (1-p) * ρ^2 := by
  apply le_of_tendsto_of_tendsto (hj.sub (hm.pow 2))
    ((hm.mul (tendsto_const_nhds.sub hm)).mul tendsto_const_nhds)
  exact Eventually.of_forall (band_bound hr)


open GP.Fixed GP.Cells
open scoped BigOperators

variable {E Y : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [Fintype Y] (U : Submodule (ZMod 2) E) [Fintype U]

/-- In the fixed-kernel test one can replace its covariance inequality
hypothesis by convergence of the correlated signs and a comparison to
their limiting joint event. The comparison is still an analytic input. -/
theorem fixed_bound_of_limits (P Q : E → Y → ℝ) {p τ ε : ℝ} {m : ℕ}
    (hp0 : 0 < p) (hp : p < 1) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hP : ∀ x y, 0 ≤ P x y) (hQ : ∀ x y, 0 ≤ Q x y)
    (nP : ∀ x, ∑ y, P x y = 1) (nQ : ∀ x, ∑ y, Q x y = 1)
    (fixedQ : ∀ x b, b ∈ U → Q (x+b) = Q x)
    (ρ joint : U → ℝ) (hr : ∀ b, |ρ b| ≤ 1)
    (hm : Tendsto (fun n => avg (band n)) atTop (nhds p))
    (hj : ∀ b, Tendsto (fun n => pair (ρ b) (band n)) atTop (nhds (joint b)))
    (hcompare : ∀ b : U, pairScore P p b.val ≤ joint b - p^2 + ε)
    (hbias : (𝔼 b : U, ρ b ^ 2) ≤ (7/8 : ℝ)^((Module.finrank (ZMod 2) U : ℝ) / width m))
    (hfour : secondMoment P ≤ 3 + ε) (hideal : original P ≤ p - τ + ε) :
    τ - Real.sqrt (3*p/(1-p)) * (7 / 8 : ℝ) ^
      ((Module.finrank (ZMod 2) U : ℝ) / (2 * width m)) - remainder p ε ≤
        𝔼 x, tv (P x) (Q x) := by
  refine fixed_bound U P Q hp0 hp he he1 hP hQ nP nQ fixedQ ρ ?_ hbias hfour hideal
  exact fun b => (hcompare b).trans
    (add_le_add (limiting_band_bound (hr b) hm (hj b)) le_rfl)

end
end GP.Covariance
