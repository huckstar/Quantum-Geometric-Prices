import GeometricPriceLean.IQPCharacterAverage
import GeometricPriceLean.IQPSingle

/-!
# Cubic fibers on an input subspace

Index the nonempty fibers by the distinct characters that occur on the
site cube, using a separate coordinate for the zero character. Normalized
Walsh rows restricted to these fibers give an exact orthonormal decomposition
of the amplitude at every point of the input coset.
-/

noncomputable section
namespace GP.FiberRows
open GP.Adaptive GP.Cubic GP.Paths GP.Single GP.Moments Module Finset
open scoped Classical BigOperators

variable {m : ℕ} (a : Site m → Bit) (y : Site m) (U : Submodule Bit (Tape m))

def σ (x : Site m) : Dual Bit U := (row (cube x)).comp U.subtype

def Index := {φ : Dual Bit U // φ ∈ Set.range (σ U) ∧ φ ≠ 0}

instance : Fintype (Index U) := by
  unfold Index
  exact (Set.finite_range (σ U)).subset
    (show {φ : Dual Bit U | φ ∈ Set.range (σ U) ∧ φ ≠ 0} ⊆ Set.range (σ U)
      from fun _ h => h.1) |>.fintype

def ξ (i : Index U) : Dual Bit U := i.val

theorem ξ_injective : Function.Injective (ξ U) := Subtype.val_injective

theorem ξ_ne (i : Index U) : ξ U i ≠ 0 := i.property.2

def key : Option (Index U) → Dual Bit U
  | none => 0
  | some i => ξ U i

theorem key_injective : Function.Injective (key U) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact (ξ_ne U j h.symm).elim
  · exact (ξ_ne U i h).elim
  · exact congrArg some (ξ_injective U h)

def index (x : Site m) : Option (Index U) :=
  if h : σ U x = 0 then none else some ⟨σ U x, ⟨x,rfl⟩, h⟩

theorem key_index (x : Site m) : key U (index U x) = σ U x := by
  unfold index
  split
  · exact Eq.symm (by assumption)
  · rfl


theorem σ_zero : σ U 0 = 0 := by
  have hz : cube (0 : Site m) = 0 := by
    funext t
    have hn : 0 < t.val.card := by rw [t.property]; decide
    obtain ⟨i,hi⟩ := card_pos.mp hn
    exact prod_eq_zero hi (show (0 : Site m) i = 0 from rfl)
  rw [σ, hz, (row_zero _).mpr rfl]
  rfl

theorem key_mem (i : Option (Index U)) : key U i ∈ Set.range (σ U) := by
  cases i with
  | none => exact ⟨0, σ_zero U⟩
  | some i => exact i.property.1

def fiber (i : Option (Index U)) : Finset (Site m) := univ.filter fun x => index U x = i

theorem mem_fiber (x : Site m) (i : Option (Index U)) :
    x ∈ fiber U i ↔ σ U x = key U i := by
  rw [fiber, mem_filter, and_iff_right (mem_univ _), ← key_index U x,
    (key_injective U).eq_iff]

theorem fiber_nonempty (i : Option (Index U)) : (fiber U i).Nonempty := by
  obtain ⟨x,hx⟩ := key_mem U i
  exact ⟨x, (mem_fiber U x i).mpr hx⟩

def p (i : Option (Index U)) := ((fiber U i).card : ℝ) / Fintype.card (Site m)

theorem p_pos (i : Option (Index U)) : 0 < p U i :=
  div_pos (Nat.cast_pos.mpr (card_pos.mpr (fiber_nonempty U i))) (by positivity)

theorem p_le_one (i : Option (Index U)) : p U i ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

theorem p_sum : ∑ i, p U i = 1 := by
  have h := sum_fiberwise univ (index U) (fun _ => (1:ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  unfold p fiber
  rw [← sum_div, h, div_self (by positivity)]

theorem nonzero_sum : ∑ i, p U (some i) = 1 - p U none := by
  have h := p_sum U
  rw [Fintype.sum_option] at h
  linarith


/-- Restrict the normalized public Walsh row to one nonempty fiber. -/
def b (i : Option (Index U)) (x : Site m) :=
  if x ∈ fiber U i then vec a y x / Real.sqrt (p U i) else 0

def coord (X : Tape m) (i : Option (Index U)) := sumPhase (b a y U i) X

theorem norm (i : Option (Index U)) : ∑ x, b a y U i x ^ 2 = 1 := by
  have h := p_pos U i
  have hs (x : Site m) : b a y U i x ^ 2 =
      if x ∈ fiber U i then (1 / Fintype.card (Site m) : ℝ) / p U i else 0 := by
    unfold b
    split
    · rw [div_pow, vec_sq, Real.sq_sqrt h.le]
    · norm_num
  simp_rw [hs]
  rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul, ← mul_div_assoc,
    ← mul_div_assoc, mul_one]
  exact div_self h.ne'

/-- The normalization and disjoint supports give an orthonormal
family in the Euclidean counting inner product. -/
theorem orthonormal (i j : Option (Index U)) :
    ∑ x, b a y U i x * b a y U j x = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [← sq, norm, if_true]
  rw [if_neg h]
  apply sum_eq_zero
  intro x _
  by_cases hi : x ∈ fiber U i
  · have hj : x ∉ fiber U j := by
      intro hj
      exact h (key_injective U (((mem_fiber U x i).mp hi).symm.trans ((mem_fiber U x j).mp hj)))
    rw [b, b, if_neg hj, mul_zero]
  · rw [b, if_neg hi, zero_mul]

theorem flat (u : ℝ) (i : Option (Index U))
    (hp : (2:ℝ)^(-(u^10)) ≤ p U i) (x : Site m) :
    |b a y U i x| ≤ flatBound m (u^10) := by
  let t := (2:ℝ)^(u^10)
  have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
  have ht0 := zero_lt_one.trans_le ht
  rw [Real.rpow_neg (by norm_num)] at hp
  have htp : 1 ≤ t * p U i := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ ht0).mp hp
  have hp' := p_pos U i
  have ht2 : 1 ≤ t^2 * p U i := htp.trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ ht (by decide : 2 ≠ 0)) hp'.le)
  unfold b flatBound
  split
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, div_pow, vec_sq, Real.sq_sqrt hp'.le, site_card, Nat.cast_pow, Nat.cast_ofNat,
      div_pow, Real.sq_sqrt (by positivity)]
    rw [div_right_comm, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ hp']
    exact ht2
  · rw [abs_zero]
    positivity


/-- Translation of the tape multiplies each coordinate by its character. -/
theorem coord_translate (X : Tape m) (u : U) (i : Option (Index U)) :
    coord a y U (X + u.val) i = coord a y U X i * paritySign (key U i u) := by
  unfold coord sumPhase
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ fiber U i
  · have he : row (cube x) u.val = key U i u :=
      LinearMap.congr_fun ((mem_fiber U x i).mp h) u
    rw [map_add, he, sign_add, mul_assoc]
  · simp [b, h]

theorem coord_invariant (X : Tape m) (u : U) :
    coord a y U (X + u.val) none = coord a y U X none := by
  simp [coord_translate, key, paritySign]

theorem fiber_contribution (X : Tape m) (i : Option (Index U)) :
    Real.sqrt (p U i) * coord a y U X i =
      ∑ x ∈ fiber U i, vec a y x * paritySign (row (cube x) X) := by
  have hp := Real.sqrt_pos.mpr (p_pos U i)
  unfold coord sumPhase
  rw [Finset.mul_sum]
  conv_rhs => rw [← filter_univ_mem (fiber U i), sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ fiber U i
  · rw [if_pos hx, b, if_pos hx, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  · simp [hx,b]

/-- Reassemble the full Walsh amplitude by partitioning the sites. -/
theorem reconstruct (X : Tape m) :
    amp a X y = ∑ i, Real.sqrt (p U i) * coord a y U X i := by
  simp_rw [fiber_contribution]
  exact (sum_fiberwise univ (index U)
    (fun x => vec a y x * paritySign (row (cube x) X))).symm

/-- Exact coset decomposition in the coordinates used by the
Gaussian comparison. The zero fiber supplies the invariant offset. -/
theorem decompose (X : Tape m) (u : U) :
    amp a (X + u.val) y = Real.sqrt (p U none) * coord a y U X none +
      ∑ i, Pisier.coeffs (ξ U) (fun j => p U (some j)) u i * coord a y U X (some i) := by
  rw [reconstruct a y U, Fintype.sum_option, coord_invariant]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  rw [coord_translate, key, Pisier.coeffs]
  ring

end GP.FiberRows
