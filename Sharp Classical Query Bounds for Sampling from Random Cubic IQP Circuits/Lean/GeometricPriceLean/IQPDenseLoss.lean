import GeometricPriceLean.IQPDenseMoments

/-!
# How many edges does the pattern fail to determine?

An active vertex is forced to one. Any vertex with an incident pair
of active vertices is also forced. A missing vertex can have a lit
pair only if that pair touches an inactive vertex equal to one.
Such an inactive vertex has no lit pair, so its degree is bounded
by the squared deviation cost from the link moment estimate.
-/
noncomputable section
namespace GP.Forced
open GP.Cubic GP.Paths GP.FiberRows Finset
open scoped Classical BigOperators
variable {m : ℕ} (H : Finset (Triple m)) (x : Site m)

def active (i : Fin m) := ∃ e ∈ H, i ∈ e.val ∧ cube x e ≠ 0

def fixed := (verts H).filter (fun i => ∃ e ∈ link H i, ∀ j ∈ pair i e, active H x j)

def weak := (verts H).filter (fun i => x i = 1 ∧ ¬active H x i)

def missing := verts H \ fixed H x

def touched (S : Finset (Fin m)) := S.biUnion (link H)

def charge := ∑ i ∈ verts H, cost H i x

theorem charge_nonneg : 0 ≤ charge H x :=
  sum_nonneg fun _ _ => cost_nonneg _ _ _

theorem active_bit (y : Site m) (hy : ∀ e ∈ H, cube y e = cube x e)
    {j : Fin m} (hj : active H x j) : y j = 1 := by
  obtain ⟨e,he,hj,hx⟩ := hj
  exact active_forces y e (by rw [hy e he]; exact hx) j hj

theorem fixed_bit (y : Site m) (hy : ∀ e ∈ H, cube y e = cube x e)
    (i : Fin m) (hi : i ∈ fixed H x) : y i = x i := by
  obtain ⟨e,he,ha⟩ := (mem_filter.mp hi).2
  obtain ⟨he,hi⟩ := mem_filter.mp he
  have hx : ∏ j ∈ e.val.erase i, x j = 1 :=
    prod_eq_one fun _ hj => active_bit H x x (fun _ _ => rfl) (ha _ hj)
  have hy' : ∏ j ∈ e.val.erase i, y j = 1 :=
    prod_eq_one fun _ hj => active_bit H x y hy (ha _ hj)
  have hh := hy e he
  unfold cube at hh
  rwa [← mul_prod_erase _ y hi, ← mul_prod_erase _ x hi, hx, hy', mul_one, mul_one] at hh

theorem weak_zero (i : Fin m) (hi : i ∈ weak H x) : Y H i x = 0 := by
  obtain ⟨h1,h2⟩ := (mem_filter.mp hi).2
  apply sum_eq_zero
  intro e he
  obtain ⟨he,hi⟩ := mem_filter.mp he
  refine if_neg fun h => h2 ⟨e,he,hi,on_active ?_⟩
  intro j hj
  by_cases hji : j=i
  · exact hji ▸ h1
  · exact h j (mem_erase.mpr ⟨hji,hj⟩)

theorem touched_degree (S : Finset (Fin m)) :
    ((touched H S).card : ℝ) ≤ ∑ i ∈ S, deg H i := by
  unfold deg touched
  exact_mod_cast (card_biUnion_le (s:=S) (t:=link H))

theorem cost_subset {S : Finset (Fin m)} (hs : S ⊆ verts H) :
    (∑ i ∈ S, cost H i x) ≤ charge H x :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cost_nonneg _ _ _)

theorem touched_weak : ((touched H (weak H x)).card : ℝ) ≤ charge H x := by
  refine (touched_degree H _).trans ((sum_le_sum ?_).trans
    (cost_subset H x (filter_subset _ _)))
  intro i hi
  have h := d_le H i x
  rw [weak_zero H x i hi,mul_zero,add_zero] at h
  exact h

theorem missing_touched (i : Fin m) (hi : i ∈ missing H x)
    (e : Triple m) (he : e ∈ H) (hie : i ∈ e.val) (hl : On (pair i e) x) :
    e ∈ touched H (weak H x) := by
  have hn : ¬ (∀ j ∈ pair i e, active H x j) := fun h =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e,
      mem_filter.mpr ⟨he,hie⟩,h⟩)
  push_neg at hn
  obtain ⟨j,hj,hn⟩ := hn
  have hje := (mem_erase.mp hj).2
  have hw : j ∈ weak H x := mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨e,he,hje⟩,hl j hj,hn⟩
  exact mem_biUnion.mpr ⟨j,hw,mem_filter.mpr ⟨he,hje⟩⟩

theorem missing_sum :
    (∑ i ∈ missing H x, Y H i x) ≤ 3 * charge H x := by
  let W := touched H (weak H x)
  have hw (e : Triple m) (he : e ∈ H) :
      (∑ i ∈ missing H x, if i ∈ e.val then lit (pair i e) x else 0) ≤
        if e ∈ W then (3:ℝ) else 0 := by
    by_cases hem : e ∈ W
    · rw [if_pos hem, ← sum_filter]
      apply le_trans (b:=∑ _i ∈ (missing H x).filter (fun i => i ∈ e.val), (1:ℝ))
      · refine sum_le_sum fun i _ => ?_
        unfold lit
        split <;> norm_num
      · rw [sum_const, nsmul_eq_mul,mul_one]
        have hcard : ((missing H x).filter (fun i => i ∈ e.val)).card ≤ 3 :=
          (card_le_card (fun _ hi => (mem_filter.mp hi).2)).trans_eq e.property
        exact_mod_cast hcard
    · rw [if_neg hem]
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      split
      · rename_i hie
        exact if_neg fun h => hem (missing_touched H x i hi e he hie h)
      · rfl
  simp only [Y,link,sum_filter]
  rw [sum_comm]
  refine (sum_le_sum hw).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (touched_weak H x)) (by norm_num)
  exact Nat.cast_le.mpr (card_le_card fun _ he => (mem_filter.mp he).2)

theorem missing_loss : ((touched H (missing H x)).card : ℝ) ≤ 25 * charge H x := by
  refine (touched_degree H _).trans (le_trans (sum_le_sum (fun i _ => d_le H i x)) ?_)
  rw [sum_add_distrib,← mul_sum]
  linarith only [cost_subset H x (S:=missing H x) sdiff_subset, missing_sum H x]

theorem fixed_count :
    H.card ≤ (fixed H x).card.choose 3 + (touched H (missing H x)).card := by
  let W := touched H (missing H x)
  have h : (H \ W).card ≤ (fixed H x).card.choose 3 := by
    rw [← card_powersetCard]
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro e he
    obtain ⟨he,hw⟩ := mem_sdiff.mp he
    refine mem_powersetCard.mpr ⟨?_,e.property⟩
    intro i hi
    by_contra hn
    have hm : i ∈ missing H x := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,he,hi⟩,hn⟩
    exact hw (mem_biUnion.mpr ⟨i,hm,mem_filter.mpr ⟨he,hi⟩⟩)
  have hl := (le_card_sdiff W H).trans h
  exact Nat.sub_le_iff_le_add.mp hl

theorem charge_mean : (𝔼 z, charge H z) ≤ 32 * ((verts H).card:ℝ)^2 := by
  unfold charge
  rw [expect_sum_comm]
  refine (sum_le_card_nsmul _ _ _ (fun i _ => cost_mean H i)).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

end GP.Forced
