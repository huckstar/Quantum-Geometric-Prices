import GeometricPriceLean.IQPFiberSupport

/-!
# Fibers on disjoint monomials

Given a prescribed product on a nonempty block of bits, at least one
assignment on the block is forbidden. Exchanging its bits with a fresh
assignment gives a counting argument that also works inside any condition
invariant under changes on the block. Iterating this argument proves the
matching bound, including for the zero character.
-/
noncomputable section
namespace GP.FiberRows
open GP.Cubic GP.Paths Finset
open scoped Classical

variable {m : ℕ}

/-- Overwrite a block by arbitrary bits and record its previous contents. -/
theorem block_count (S : Finset (Fin m)) (W C : Finset (Site m))
    (hclosed : ∀ x ∈ W, ∀ y : Site m, (∀ j ∉ S, y j = x j) → y ∈ C)
    (b : S → Bit) (hb : ∀ x ∈ W, (fun j : S => x j.val) ≠ b) :
    W.card * 2^S.card ≤ C.card * (2^S.card - 1) := by
  let B := univ.erase b
  let replace (x : Site m) (u : S → Bit) : Site m :=
    fun j => if hj : j ∈ S then u ⟨j,hj⟩ else x j
  have hr (x : W) (u : S → Bit) : replace x.val u ∈ C :=
    hclosed _ x.property _ (fun j hj => dif_neg hj)
  have hm (x : W) : (fun j : S => x.val j.val) ∈ B :=
    mem_erase.mpr ⟨hb _ x.property, mem_univ _⟩
  let f (v : ↥W × (S → Bit)) : ↥C × ↥B :=
    (⟨replace v.1.val v.2, hr v.1 v.2⟩, ⟨fun j => v.1.val j.val, hm v.1⟩)
  have hi : Function.Injective f := by
    intro v w he
    have he' : replace v.1.val v.2 = replace w.1.val w.2 :=
      congrArg Subtype.val (congrArg Prod.fst he)
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext j
      by_cases hj : j ∈ S
      · exact congrFun (congrArg Subtype.val (congrArg Prod.snd he)) ⟨j,hj⟩
      · simpa only [replace, dif_neg hj] using congrFun he' j
    · funext j
      simpa only [replace, dif_pos j.property] using congrFun he' j.val
  have h := Fintype.card_le_of_injective f hi
  have hB : B.card = 2^S.card - 1 := by
    rw [show B = univ.erase b from rfl, card_erase_of_mem (mem_univ _), card_univ,
      assignment_card]
  simpa only [Fintype.card_prod, Fintype.card_coe, assignment_card, hB] using h

/-- One assignment always realizes the opposite product bit. -/
theorem avoid_product (S : Finset (Fin m)) (hS : S.Nonempty) (v : Bit) :
    ∃ b : S → Bit, ∀ x : Site m, (∏ j ∈ S, x j) = v → (fun j : S => x j.val) ≠ b := by
  by_cases hv : v = 0
  · refine ⟨fun _ => 1, ?_⟩
    intro x hx he
    have h : (∏ j ∈ S, x j) = 1 := prod_eq_one (fun j hj => congrFun he ⟨j,hj⟩)
    exact one_ne_zero (h.symm.trans (hx.trans hv))
  · refine ⟨fun _ => 0, ?_⟩
    intro x hx he
    obtain ⟨j,hj⟩ := hS
    exact hv (hx.symm.trans (prod_eq_zero hj (congrFun he ⟨j,hj⟩)))

variable {ι : Type*}

def pattern (C : Finset (Site m)) (T : Finset ι) (w : ι → Finset (Fin m))
    (v : ι → Bit) :=
  C.filter (fun x : Site m => ∀ e ∈ T, (∏ j ∈ w e, x j : Bit) = v e)

theorem mem_pattern {C : Finset (Site m)} {T : Finset ι} {w : ι → Finset (Fin m)}
    {v : ι → Bit} {x : Site m} :
    x ∈ pattern C T w v ↔ x ∈ C ∧ ∀ e ∈ T, (∏ j ∈ w e, x j) = v e := by
  rw [pattern, mem_filter]

theorem pattern_bound (C : Finset (Site m)) (T : Finset ι) (w : ι → Finset (Fin m))
    (v : ι → Bit) {k : ℕ} (hk : 0 < k) (hw : ∀ e ∈ T, (w e).card = k)
    (hd : (T : Set ι).PairwiseDisjoint w)
    (hc : ∀ e ∈ T, ∀ x ∈ C, ∀ y : Site m, (∀ j ∉ w e, y j = x j) → y ∈ C) :
    ((pattern C T w v).card : ℝ) ≤ (((2^k - 1 : ℕ) : ℝ) / 2^k)^T.card * C.card := by
  induction T using Finset.induction_on with
  | empty => simp [pattern]
  | @insert e T he ih =>
    rw [coe_insert] at hd
    obtain ⟨hd',hdis⟩ := (Set.pairwiseDisjoint_insert_of_not_mem
      (show e ∉ (T : Set ι) from he)).mp hd
    have htail := ih (fun f hf => hw f (mem_insert_of_mem hf)) hd'
      (fun f hf => hc f (mem_insert_of_mem hf))
    have hwe := hw e (mem_insert_self e T)
    obtain ⟨b,hb⟩ := avoid_product (w e) (card_pos.mp (hwe.symm ▸ hk)) (v e)
    have hcount : (pattern C (insert e T) w v).card * 2^(w e).card ≤
        (pattern C T w v).card * (2^(w e).card - 1) := by
      apply block_count _ _ _ _ b
      · exact fun x hx => hb x ((mem_pattern.mp hx).2 e (mem_insert_self _ _))
      · intro x hx y hy
        obtain ⟨hxC,hxT⟩ := mem_pattern.mp hx
        refine mem_pattern.mpr ⟨hc e (mem_insert_self _ _) x hxC y hy, ?_⟩
        intro f hf
        refine Eq.trans ?_ (hxT f (mem_insert_of_mem hf))
        exact prod_congr rfl (fun j hj => hy j (fun h => disjoint_left.mp (hdis f hf) h hj))
    rw [hwe] at hcount
    rw [card_insert_of_not_mem he, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htail (by positivity))
    rw [mul_comm, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast hcount

theorem matching_bound (T : Finset (Triple m))
    (hT : (T : Set (Triple m)).PairwiseDisjoint (fun e => e.val))
    (i : Option (Index (coordinate T))) :
    p (coordinate T) i ≤ (7 / 8 : ℝ)^T.card := by
  obtain ⟨x,hx⟩ := fiber_nonempty (coordinate T) i
  have he : fiber (coordinate T) i = pattern univ T Subtype.val (cube x) := by
    ext y
    rw [mem_fiber, ← (mem_fiber _ _ _).mp hx, coordinate_eq, mem_pattern,
      and_iff_right (mem_univ _)]
    rfl
  have h := pattern_bound univ T Subtype.val (cube x) (by decide : 0 < 3)
    (fun e _ => e.property) hT (fun _ _ _ _ _ _ => mem_univ _)
  rw [p, he, div_le_iff₀ (by positivity)]
  rw [card_univ] at h
  norm_num at h ⊢
  exact h

end GP.FiberRows


namespace GP.FiberRows
open GP.Cubic GP.Paths Finset
open scoped Classical
variable {m : ℕ} (T : Finset (Triple m)) (R : Finset (Fin m)) (B : ℕ)

/-- At each center there are B triples with disjoint remaining pairs.
Those pairs avoid all centers, but pairs at different centers may overlap. -/
def Stars : Prop := ∀ c ∈ R, ∃ W ⊆ T, W.card = B ∧
  (∀ e ∈ W, c ∈ e.val ∧ Disjoint R (e.val.erase c)) ∧
  (W : Set (Triple m)).PairwiseDisjoint (fun e => e.val.erase c)

def centerBits (x : Site m) : R → Bit := fun j => x j.val

def centerZero : Finset (Site m) :=
  univ.filter (fun x => centerBits R x = 0)

/-- After conditioning on all center bits with at least one nonzero,
one matching of pairs already gives the full exponent. -/
theorem star_slice (h : Stars T R B) (i : Option (Index (coordinate T))) (u : R → Bit)
    (hu : u ≠ 0) :
    (((fiber (coordinate T) i).filter (fun x => centerBits R x = u)).card : ℝ) ≤
      (3/4 : ℝ)^B * (univ.filter (fun x => centerBits R x = u)).card := by
  obtain ⟨c,hc⟩ : ∃ c, u c ≠ 0 := by
    by_contra! hn
    exact hu (funext hn)
  have hc1 : u c = 1 := (show ∀ b : Bit, b ≠ 0 → b = 1 by decide) _ hc
  obtain ⟨W,hWT,hW,hsp,hd⟩ := h c.val c.property
  let C := univ.filter (fun x => centerBits R x = u)
  let w (e : Triple m) := e.val.erase c.val
  obtain ⟨z,hz⟩ := fiber_nonempty (coordinate T) i
  have hw (e) (he : e ∈ W) : (w e).card = 2 := by
    unfold w
    rw [card_erase_of_mem (hsp e he).1, e.property]
  have hC (e) (he : e ∈ W) (x) (hx : x ∈ C) (y : Site m)
      (hxy : ∀ j ∉ w e, y j = x j) : y ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, Eq.trans ?_ (mem_filter.mp hx).2⟩
    exact funext fun j => hxy j.val (fun hj =>
      disjoint_left.mp (hsp e he).2 j.property hj)
  have hb := pattern_bound C W w (cube z) (by decide : 0 < 2) hw hd hC
  rw [hW] at hb
  norm_num at hb
  refine le_trans ?_ hb
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hxi,hxu⟩ := mem_filter.mp hx
  refine mem_pattern.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxu⟩,?_⟩
  intro e he
  have heq := ((mem_fiber _ _ _).mp hxi).trans ((mem_fiber _ _ _).mp hz).symm
  have hx1 : x c.val = 1 := (congrFun hxu c).trans hc1
  have hp := mul_prod_erase e.val x (hsp e he).1
  rw [hx1, one_mul] at hp
  exact hp.trans ((coordinate_eq T x z).mp heq e (hWT he))

theorem star_residual (h : Stars T R B) (i : Option (Index (coordinate T))) :
    (((fiber (coordinate T) i) \ centerZero R).card : ℝ) ≤
      (3/4 : ℝ)^B * Fintype.card (Site m) := by
  let A := (fiber (coordinate T) i) \ centerZero R
  have hs (D : Finset (Site m)) :
      ∑ u, ((D.filter fun x => centerBits R x = u).card : ℝ) = (D.card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_fiberwise D (centerBits R) (fun _ => (1:ℝ))
  rw [← hs A, ← card_univ, ← hs univ, mul_sum]
  apply sum_le_sum
  intro u _
  by_cases hu : u = 0
  · subst u
    have hem : A.filter (fun x => centerBits R x = 0) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      obtain ⟨hxA,hx0⟩ := mem_filter.mp hx
      exact (mem_sdiff.mp hxA).2 (mem_filter.mpr ⟨mem_univ _,hx0⟩)
    rw [hem,card_empty,Nat.cast_zero]
    positivity
  · exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))).trans
      (star_slice T R B h i u hu)

theorem star_nonzero_bound (h : Stars T R B)
    (hcover : ∀ e ∈ T, ∃ c ∈ R, c ∈ e.val) (i : Index (coordinate T)) :
    p (coordinate T) (some i) ≤ (3/4 : ℝ)^B := by
  rw [p, div_le_iff₀ (by positivity)]
  refine le_trans ?_ (star_residual T R B h (some i))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_sdiff.mpr ⟨hx, ?_⟩
  intro hz
  have hz0 : x ∈ fiber (coordinate T) none := by
    rw [coordinate_zero]
    intro e he
    obtain ⟨c,hc,hce⟩ := hcover e he
    exact prod_eq_zero hce (congrFun (mem_filter.mp hz).2 ⟨c,hc⟩)
  exact ξ_ne _ i (((mem_fiber _ _ _).mp hx).symm.trans ((mem_fiber _ _ _).mp hz0))

end GP.FiberRows


namespace GP.FiberRows
open GP.Cubic GP.Paths Finset
open scoped Classical
variable {m : ℕ} (T : Finset (Triple m)) (R : Finset (Fin m)) (B : ℕ)

theorem center_zero_bound :
    ((centerZero R).card : ℝ) ≤ (1/2:ℝ)^R.card * Fintype.card (Site m) := by
  let w := fun i : Fin m => ({i} : Finset (Fin m))
  have hd : (R : Set (Fin m)).PairwiseDisjoint w := by
    intro i _ j _ hij
    simp [w,Ne.symm hij]
  have hb := pattern_bound univ R w (fun _ => 0) (by decide : 0 < 1)
    (fun _ _ => card_singleton _) hd (fun _ _ _ _ _ _ => mem_univ _)
  rw [card_univ] at hb
  norm_num at hb ⊢
  refine le_trans ?_ hb
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_pattern.mpr ⟨mem_univ _, ?_⟩
  intro i hi
  rw [show w i = {i} from rfl, prod_singleton]
  exact congrFun (mem_filter.mp hx).2 ⟨i,hi⟩

theorem star_zero_bound (h : Stars T R B) :
    p (coordinate T) none ≤ (1/2 : ℝ)^R.card + (3/4 : ℝ)^B := by
  rw [p, div_le_iff₀ (by positivity), add_mul]
  refine le_trans ?_ (add_le_add (center_zero_bound R) (star_residual T R B h none))
  let F := fiber (coordinate T) none
  have hs : F ⊆ centerZero R ∪ (F \ centerZero R) := by
    intro x hx
    by_cases hz : x ∈ centerZero R
    · exact mem_union_left _ hz
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hz⟩)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

end GP.FiberRows

