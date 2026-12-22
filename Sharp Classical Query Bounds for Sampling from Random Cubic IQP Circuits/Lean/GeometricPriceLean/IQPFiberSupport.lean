import GeometricPriceLean.IQPFiberRows

/-!
# Coordinate support of the cubic evaluation map

If all monomials occurring in a subspace use coordinates in S, fixing
the bits in S fixes the fiber. An injection remembers these bits and
overwrites them by the corresponding bits of one chosen fiber member.
This counts the entire free subcube without any independence hypothesis
on the monomials.
-/
noncomputable section
namespace GP.FiberRows
open GP.Cubic GP.Paths Finset
open scoped Classical

variable {m : ℕ} (U : Submodule Bit (Tape m)) (S : Finset (Fin m))

def Supported : Prop := ∀ u : U, ∀ e : Triple m, ¬ e.val ⊆ S → u.val e = 0

theorem σ_eq_of_supported (h : Supported U S) {x y : Site m}
    (hxy : ∀ j ∈ S, x j = y j) : σ U x = σ U y := by
  apply LinearMap.ext
  intro u
  change row (cube x) u.val = row (cube y) u.val
  rw [row_eval, row_eval]
  apply sum_congr rfl
  intro e _
  by_cases he : e.val ⊆ S
  · have hprod : cube x e = cube y e := prod_congr rfl (fun j hj => hxy j (he hj))
    rw [hprod]
  · rw [h u e he, mul_zero, mul_zero]

theorem fiber_slice (h : Supported U S) (i : Option (Index U)) {x y : Site m}
    (hx : x ∈ fiber U i) (hxy : ∀ j ∈ S, y j = x j) : y ∈ fiber U i := by
  rw [mem_fiber] at hx ⊢
  exact (σ_eq_of_supported U S h hxy).trans hx

/-- Extend an assignment of the supported coordinates by zeros. -/
def extendBits (bits : S → Bit) : Site m :=
  fun j => if hj : j ∈ S then bits ⟨j,hj⟩ else 0

theorem assignment_card : Fintype.card (S → Bit) = 2 ^ S.card := by
  simp [Fintype.card_fun, Bit, ZMod.card]

/-- The count includes the zero fiber. -/
theorem card_bound (h : Supported U S) :
    Fintype.card (Option (Index U)) ≤ 2 ^ S.card := by
  rw [← assignment_card S]
  apply Fintype.card_le_of_surjective (fun bits : S → Bit => index U (extendBits S bits))
  intro i
  obtain ⟨x,hx⟩ := key_mem U i
  refine ⟨fun j => x j.val, key_injective U ?_⟩
  rw [key_index]
  refine (σ_eq_of_supported U S h ?_).trans hx
  intro j hj
  simp [extendBits, hj]

/-- Retaining the bits in S in the first coordinate makes the overwrite
into an injection into assignment × fiber. -/
theorem fiber_count (h : Supported U S) (i : Option (Index U)) :
    Fintype.card (Site m) ≤ 2 ^ S.card * (fiber U i).card := by
  obtain ⟨x,hx⟩ := fiber_nonempty U i
  let fixBits (y : Site m) : Site m := fun j => if j ∈ S then x j else y j
  have hf (y : Site m) : fixBits y ∈ fiber U i :=
    fiber_slice U S h i hx (fun j hj => if_pos hj)
  let f (y : Site m) : (S → Bit) × ↥(fiber U i) :=
    (fun j => y j.val, ⟨fixBits y, hf y⟩)
  have hi : Function.Injective f := by
    intro y z he
    ext j
    by_cases hj : j ∈ S
    · exact congrFun (congrArg Prod.fst he) ⟨j,hj⟩
    · have he' : fixBits y = fixBits z := congrArg Subtype.val (congrArg Prod.snd he)
      simpa only [fixBits, if_neg hj] using congrFun he' j
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, assignment_card, Fintype.card_coe] at hc
  exact hc

theorem mass_bound (h : Supported U S) (i : Option (Index U)) :
    (1 : ℝ) / (2 : ℝ) ^ S.card ≤ p U i := by
  rw [p, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast fiber_count U S h i

/-- Uniform dimension and minimum-mass bounds in the smoothing parameters. -/
theorem support_bounds (h : Supported U S) {D u : ℝ}
    (hsize : (2 : ℝ)^S.card ≤ D) (hD : D ≤ (2 : ℝ)^(u^10)) :
    (Fintype.card (Option (Index U)) : ℝ) ≤ D ∧
      ∀ i, (2 : ℝ)^(-(u^10)) ≤ p U i := by
  refine ⟨le_trans ?_ hsize, fun i => le_trans ?_ (mass_bound U S h i)⟩
  · exact_mod_cast card_bound U S h
  · rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (hsize.trans hD)

end GP.FiberRows


namespace GP.FiberRows
open GP.Cubic GP.Paths Finset
open scoped Classical

variable {m : ℕ} (U : Submodule Bit (Tape m)) (S : Finset (Fin m))

/-- It suffices to check coordinate support on generators of the space. -/
theorem support_of_generators (G : Set (Tape m)) (hu : U ≤ Submodule.span Bit G)
    (hg : ∀ g ∈ G, ∀ e : Triple m, ¬ e.val ⊆ S → g e = 0) : Supported U S := by
  intro u e he
  refine Submodule.span_induction (p := fun v _ => v e = 0) ?_ ?_ ?_ ?_ (hu u.property)
  · exact fun g h => hg g h e he
  · rfl
  · intro x y _ _ hx hy
    rw [Pi.add_apply, hx, hy, zero_add]
  · intro a x _ hx
    rw [Pi.smul_apply, hx, smul_zero]

/-- The subspace allowing arbitrary changes of the named coefficients. -/
def coordinate (T : Finset (Triple m)) : Submodule Bit (Tape m) :=
  GP.Adaptive.supported Bit T

variable (T : Finset (Triple m))

theorem coordinate_single (e : Triple m) (he : e ∈ T) :
    (Pi.single e 1 : Tape m) ∈ coordinate T := by
  intro t ht
  exact Pi.single_eq_of_ne (show t ≠ e from fun h => ht (h.symm ▸ he)) _

theorem coordinate_support :
    Supported (coordinate T) (T.biUnion Subtype.val) := by
  intro u e he
  exact GP.Adaptive.mem_supported.mp u.property e
    (fun h => he (fun _ hj => mem_biUnion.mpr ⟨e,h,hj⟩))

theorem coordinate_size : (T.biUnion Subtype.val).card ≤ 3 * T.card := by
  apply card_biUnion_le.trans
  simp [show ∀ e : Triple m, e.val.card = 3 from fun e => e.property, Nat.mul_comm]

theorem coordinate_bounds {K : ℕ} (hT : T.card ≤ K) :
    Fintype.card (Option (Index (coordinate T))) ≤ 2^(3*K) ∧
    ∀ i, 1 / (2:ℝ)^(3*K) ≤ p (coordinate T) i := by
  have hsize := (coordinate_size T).trans (Nat.mul_le_mul_left 3 hT)
  have h := coordinate_support T
  refine ⟨(card_bound _ _ h).trans (Nat.pow_le_pow_right (by decide) hsize), ?_⟩
  intro i
  exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀
    (show (1:ℝ) ≤ 2 by norm_num) hsize)).trans (mass_bound _ _ h i)

/-- The characters agree exactly when every selected triple has the same
activation bit on the two sites. -/
theorem coordinate_eq (x y : Site m) :
    σ (coordinate T) x = σ (coordinate T) y ↔ ∀ e ∈ T, cube x e = cube y e := by
  constructor
  · intro h e he
    have hs := DFunLike.congr_fun h ⟨Pi.single e 1, coordinate_single T e he⟩
    change row (cube x) (Pi.single e 1) = row (cube y) (Pi.single e 1) at hs
    rwa [row_single, row_single] at hs
  · intro h
    apply LinearMap.ext
    intro u
    change row (cube x) u.val = row (cube y) u.val
    rw [row_eval, row_eval]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ T
    · rw [h e he]
    · rw [GP.Adaptive.mem_supported.mp u.property e he, mul_zero, mul_zero]

theorem coordinate_fiber (x y : Site m) :
    x ∈ fiber (coordinate T) (index (coordinate T) y) ↔ ∀ e ∈ T, cube x e = cube y e := by
  rw [mem_fiber, key_index, coordinate_eq]

theorem coordinate_zero (x : Site m) :
    x ∈ fiber (coordinate T) none ↔ ∀ e ∈ T, cube x e = 0 := by
  have hz (e : Triple m) : cube (0 : Site m) e = 0 := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < e.val.card by rw [e.property]; decide)
    exact prod_eq_zero hj (show (0 : Site m) j = 0 from rfl)
  rw [mem_fiber, key, ← σ_zero, coordinate_eq]
  simp only [hz]

/-- The zero-fiber mass is the fraction of sites with no active named triple. -/
theorem coordinate_zero_mass :
    p (coordinate T) none =
      ((univ.filter fun x : Site m => ∀ e ∈ T, cube x e = 0).card : ℝ) / (2:ℝ)^m := by
  have h : fiber (coordinate T) none = univ.filter fun x : Site m => ∀ e ∈ T, cube x e = 0 := by
    ext x
    rw [coordinate_zero, mem_filter, and_iff_right (mem_univ _)]
  rw [p, h, site_card, Nat.cast_pow, Nat.cast_ofNat]

end GP.FiberRows


namespace GP.FiberRows
open GP.Cubic GP.Paths Finset
open scoped Classical

variable {m : ℕ} (U : Submodule Bit (Tape m)) (S : Finset (Fin m))

/-- The reverse injection applies whenever a pattern forces a fixed value
on every bit of S. It may force additional constraints outside S. -/
theorem forced_mass (i : Option (Index U))
    (hf : ∀ x ∈ fiber U i, ∀ y ∈ fiber U i, ∀ j ∈ S, x j = y j) :
    p U i ≤ 1 / (2:ℝ)^S.card := by
  let f (v : ↥(fiber U i) × (S → Bit)) : Site m :=
    fun j => if hj : j ∈ S then v.2 ⟨j,hj⟩ else v.1.val j
  have hin : Function.Injective f := by
    intro v w he
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext j
      by_cases hj : j ∈ S
      · exact hf v.1.val v.1.property w.1.val w.1.property j hj
      · simpa only [f, dif_neg hj] using congrFun he j
    · funext j
      simpa only [f, dif_pos j.property] using congrFun he j.val
  have hc := Fintype.card_le_of_injective f hin
  rw [Fintype.card_prod, Fintype.card_coe, assignment_card] at hc
  rw [p, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hc

variable (T : Finset (Triple m))

theorem active_forces (x : Site m) (e : Triple m) (h : cube x e ≠ 0) (j : Fin m)
    (hj : j ∈ e.val) : x j = 1 := by
  have hn : x j ≠ 0 := fun he => h (prod_eq_zero hj he)
  have hb : ∀ b : Bit, b ≠ 0 → b = 1 := by decide
  exact hb _ hn

/-- Active triples can overlap. The bound counts each forced site only once. -/
theorem active_mass (i : Option (Index (coordinate T))) (x : Site m)
    (hx : x ∈ fiber (coordinate T) i)
    (hS : ∀ j ∈ S, ∃ e ∈ T, j ∈ e.val ∧ cube x e ≠ 0) :
    p (coordinate T) i ≤ 1 / (2:ℝ)^S.card := by
  have h1 (y : Site m) (hy : y ∈ fiber (coordinate T) i) (j : Fin m) (hj : j ∈ S) :
      y j = 1 := by
    obtain ⟨e,he,hj',hne⟩ := hS j hj
    have h := ((mem_fiber _ _ _).mp hy).trans ((mem_fiber _ _ _).mp hx).symm
    exact active_forces y e (by rw [(coordinate_eq T y x).mp h e he]; exact hne) j hj'
  exact forced_mass _ S i (fun y hy z hz j hj => (h1 y hy j hj).trans (h1 z hz j hj).symm)

/-- A nonzero activation pattern includes at least one active triple. -/
theorem nonzero_coordinate_mass (i : Index (coordinate T)) :
    p (coordinate T) (some i) ≤ 1 / 8 := by
  obtain ⟨x,hx⟩ := fiber_nonempty (coordinate T) (some i)
  have hn : x ∉ fiber (coordinate T) none := by
    intro h
    exact ξ_ne _ i (((mem_fiber _ _ _).mp hx).symm.trans ((mem_fiber _ _ _).mp h))
  rw [coordinate_zero] at hn
  push_neg at hn
  obtain ⟨e,he,hact⟩ := hn
  have h := active_mass e.val T (some i) x hx (fun _ hj => ⟨e,he,hj,hact⟩)
  rw [e.property] at h
  norm_num at h ⊢
  exact h

end GP.FiberRows

