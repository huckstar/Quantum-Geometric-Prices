import GeometricPriceLean.IQPMatching

/-!
# Cubic fibers of a sunflower

When every core bit is one, the activation pattern is the product
pattern on the disjoint petals. Otherwise every triple is inactive.
The latter event has probability at most three quarters, since the core
has at most two bits. The empty core is included.
-/
noncomputable section
namespace GP.FiberRows
open GP.Cubic GP.Paths Finset
open scoped Classical

variable {m : ℕ} (T : Finset (Triple m)) (R : Finset (Fin m))

def coreOff : Finset (Site m) :=
  univ.filter (fun x => centerBits R x ≠ 1)

/-- The core fails to be all ones on at most three quarters of the cube. -/
theorem core_off_count (hr : R.card ≤ 2) :
    ((coreOff R).card : ℝ) ≤ 3 / 4 * Fintype.card (Site m) := by
  have hc := block_count R (coreOff R) univ (fun _ _ _ _ => mem_univ _) 1
    (fun _ hx => (mem_filter.mp hx).2)
  rw [card_univ] at hc
  have h : (coreOff R).card * 4 ≤ 3 * Fintype.card (Site m) := by
    have hs : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
    rcases hs with hs | hs | hs <;> rw [hs] at hc <;> norm_num1 at hc <;> omega
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  exact_mod_cast h

/-- If the core is off, every triple containing it has product zero. -/
theorem core_off_subset (hsub : ∀ e ∈ T, R ⊆ e.val) :
    coreOff R ⊆ fiber (coordinate T) none := by
  intro x hx
  have hn : centerBits R x ≠ 1 := (mem_filter.mp hx).2
  obtain ⟨j,hj⟩ : ∃ j : R, x j.val ≠ 1 := by
    by_contra! h
    exact hn (funext h)
  have hz : x j.val = 0 := (show ∀ b : Bit, b ≠ 1 → b = 0 by decide) _ hj
  rw [coordinate_zero]
  exact fun e he => prod_eq_zero (hsub e he j.property) hz

/-- A petal has one, two or three bits. In each case, at least one
assignment is excluded by any specified product bit. -/
theorem petal_ratio (hr : R.card ≤ 2) :
    (((2^(3 - R.card) - 1 : ℕ) : ℝ) / 2^(3 - R.card)) ≤ 7 / 8 := by
  have hs : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases hs with hs | hs | hs <;> rw [hs] <;> norm_num

/-- The active-core part of every fiber has small mass. This includes
the active-core contribution to the zero fiber. -/
theorem petal_active (hr : R.card ≤ 2) (hsub : ∀ e ∈ T, R ⊆ e.val)
    (hd : (T : Set (Triple m)).PairwiseDisjoint (fun e => e.val \ R))
    (i : Option (Index (coordinate T))) :
    (((fiber (coordinate T) i) \ coreOff R).card : ℝ) ≤
      (7/8 : ℝ)^T.card * Fintype.card (Site m) := by
  let w (e : Triple m) := e.val \ R
  have hw (e : Triple m) (he : e ∈ T) : (w e).card = 3 - R.card := by
    have h := card_sdiff_add_card_eq_card (hsub e he)
    rw [e.property] at h
    unfold w
    omega
  obtain ⟨z,hz⟩ := fiber_nonempty (coordinate T) i
  have hpat := pattern_bound univ T w (cube z) (show 0 < 3 - R.card by omega)
    hw hd (fun _ _ _ _ _ _ => mem_univ _)
  have hs : fiber (coordinate T) i \ coreOff R ⊆ pattern univ T w (cube z) := by
    intro x hx
    obtain ⟨hx',hxon⟩ := mem_sdiff.mp hx
    have hon : centerBits R x = 1 := by
      by_contra he
      exact hxon (mem_filter.mpr ⟨mem_univ _,he⟩)
    have hprod : ∏ j ∈ R, x j = 1 := prod_eq_one (fun j hj => congrFun hon ⟨j,hj⟩)
    have heq := ((mem_fiber _ _ _).mp hx').trans ((mem_fiber _ _ _).mp hz).symm
    refine mem_pattern.mpr ⟨mem_univ _, ?_⟩
    intro e he
    have hp := prod_sdiff (f := x) (hsub e he)
    rw [hprod, mul_one] at hp
    exact hp.trans ((coordinate_eq T x z).mp heq e he)
  rw [card_univ] at hpat
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (hpat.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (petal_ratio R hr) T.card)
      (Nat.cast_nonneg _)))

/-- Uniform sunflower bounds, including the possibility of an empty core. -/
theorem petal_bound (hr : R.card ≤ 2) (hsub : ∀ e ∈ T, R ⊆ e.val)
    (hd : (T : Set (Triple m)).PairwiseDisjoint (fun e => e.val \ R)) :
    (∀ i, p (coordinate T) (some i) ≤ (7/8 : ℝ)^T.card) ∧
      p (coordinate T) none ≤ 3/4 + (7/8 : ℝ)^T.card := by
  constructor
  · intro i
    rw [p, div_le_iff₀ (by positivity)]
    refine le_trans ?_ (petal_active T R hr hsub hd (some i))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    refine mem_sdiff.mpr ⟨hx, ?_⟩
    intro hoff
    have hz := core_off_subset T R hsub hoff
    exact ξ_ne _ i (((mem_fiber _ _ _).mp hx).symm.trans ((mem_fiber _ _ _).mp hz))
  · rw [p, div_le_iff₀ (by positivity), add_mul]
    refine le_trans ?_ (add_le_add (core_off_count R hr) (petal_active T R hr hsub hd none))
    have hc := card_sdiff_add_card_eq_card (core_off_subset T R hsub)
    rw [add_comm]
    exact_mod_cast hc.ge

end GP.FiberRows

