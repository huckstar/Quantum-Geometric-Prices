import GeometricPriceLean.IQPCubic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Sunflowers in a uniform family

A maximum disjoint subfamily either supplies an empty-core sunflower
or gives a small set meeting every member. Erasing a high-incidence
point reduces the uniformity by one without identifying two members.
The indices remain the original triples throughout the induction.
-/

noncomputable section
namespace GP.Sunflower
open GP.Cubic Finset
open scoped Classical

variable {α E : Type} [DecidableEq α]


omit [DecidableEq α] in
/-- A maximum disjoint family supplies a transversal, provided all
members have positive size. -/
theorem transversal (H : Finset E) (w : E → Finset α) (hn : ∀ e ∈ H, (w e).Nonempty) :
    ∃ T ⊆ H, (T : Set E).PairwiseDisjoint w ∧
      ∀ e ∈ H, ∃ x ∈ w e, ∃ f ∈ T, x ∈ w f := by
  let candidates := H.powerset.filter fun T : Finset E => (T : Set E).PairwiseDisjoint w
  have hc : candidates.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp
  obtain ⟨T,hT,hmax⟩ := exists_max_image candidates card hc
  obtain ⟨hsub,hd⟩ := mem_filter.mp hT
  have ht := mem_powerset.mp hsub
  refine ⟨T,ht,hd,?_⟩
  intro e he
  by_contra h
  have hdis (f) (hf : f ∈ T) : Disjoint (w e) (w f) :=
    disjoint_left.mpr fun x hxe hxf => h ⟨x,hxe,f,hf,hxf⟩
  have hne : e ∉ T := by
    intro h'
    obtain ⟨x,hx⟩ := hn e he
    exact h ⟨x,hx,e,h',hx⟩
  have hmore : insert e T ∈ candidates := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset he ht),?_⟩
    rw [coe_insert]
    exact hd.insert fun f hf _ => hdis f hf
  have hb := hmax _ hmore
  rw [card_insert_of_not_mem hne] at hb
  omega

/-- The strict Erdős–Rado threshold, for arbitrary uniformity. The
members can be indexed by any labels, provided the supports are distinct. -/
theorem uniform (r k : ℕ) (H : Finset E) (w : E → Finset α)
    (hin : Set.InjOn w H) (hw : ∀ e ∈ H, (w e).card = r)
    (h : r.factorial * (k-1)^r < H.card) (hk : 2 ≤ k) :
    ∃ T ⊆ H, T.card = k ∧ ∃ R : Finset α, R.card < r ∧
      (∀ e ∈ T, R ⊆ w e) ∧ (T : Set E).PairwiseDisjoint (fun e => w e \ R) := by
  induction r generalizing H w with
  | zero =>
    have hs : H.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      hin ha hb ((card_eq_zero.mp (hw a ha)).trans (card_eq_zero.mp (hw b hb)).symm)
    simp only [Nat.factorial_zero, pow_zero, mul_one] at h
    omega
  | succ r ih =>
    obtain ⟨M,hM,hd,hcover⟩ := transversal H w
      (fun e he => card_pos.mp (by rw [hw e he]; omega))
    by_cases hl : k ≤ M.card
    · obtain ⟨T,hT⟩ := powersetCard_nonempty.mpr hl
      obtain ⟨ht,hk'⟩ := mem_powersetCard.mp hT
      refine ⟨T,ht.trans hM,hk',∅,by simp,fun _ _ => empty_subset _,?_⟩
      simpa using (show (T : Set E).PairwiseDisjoint w from
        fun _ ha _ hb hne => hd (ht ha) (ht hb) hne)
    let S := M.biUnion w
    let through := fun x : α => H.filter fun e => x ∈ w e
    have hs : S.card ≤ (k-1) * (r+1) := by
      rw [show S = M.biUnion w from rfl, card_biUnion hd]
      refine (sum_le_card_nsmul _ _ (r+1) (fun e he => (hw e (hM he)).le)).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hbig : ∃ x ∈ S, r.factorial * (k-1)^r < (through x).card := by
      by_contra! hsmall
      have hsub : H ⊆ S.biUnion through := by
        intro e he
        obtain ⟨x,hx,f,hf,hxf⟩ := hcover e he
        exact mem_biUnion.mpr ⟨x,mem_biUnion.mpr ⟨f,hf,hxf⟩,mem_filter.mpr ⟨he,hx⟩⟩
      apply not_le.mpr h
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      refine (sum_le_card_nsmul _ _ _ hsmall).trans ?_
      rw [smul_eq_mul]
      refine (Nat.mul_le_mul_right _ hs).trans_eq ?_
      rw [Nat.factorial_succ, pow_succ]
      ring
    obtain ⟨x,_,hx⟩ := hbig
    let erasePoint := fun e => (w e).erase x
    have hu (e : E) (he : e ∈ through x) : e ∈ H ∧ x ∈ w e := mem_filter.mp he
    have hi : Set.InjOn erasePoint (through x) := by
      intro a ha b hb hab
      have hh := congrArg (insert x) hab
      unfold erasePoint at hh
      rw [insert_erase (hu a ha).2, insert_erase (hu b hb).2] at hh
      exact hin (hu a ha).1 (hu b hb).1 hh
    have hr (e : E) (he : e ∈ through x) : (erasePoint e).card = r := by
      rw [show erasePoint e = (w e).erase x from rfl, card_erase_of_mem (hu e he).2,
        hw e (hu e he).1, Nat.add_sub_cancel]
    obtain ⟨T,hT,hcard,R,hR,hcore,hdis⟩ := ih (through x) erasePoint hi hr hx
    refine ⟨T,hT.trans (filter_subset _ _),hcard,insert x R,
      (card_insert_le _ _).trans_lt (by omega),?_,?_⟩
    · intro e he
      exact insert_subset (hu _ (hT he)).2 ((hcore e he).trans (erase_subset _ _))
    · have he (e : E) : w e \ insert x R = erasePoint e \ R := by
        ext y
        simp [erasePoint, and_assoc, and_left_comm, and_comm]
      simp_rw [he]
      exact hdis


/-- A family of at least 6 k³ unread triples contains k triples
whose common core has size at most two and whose petals are disjoint. -/
theorem extract {m : ℕ} (H : Finset (Triple m)) (k : ℕ) (hk : 2 ≤ k)
    (h : 6*k^3 ≤ H.card) :
    ∃ T ⊆ H, T.card = k ∧ ∃ R : Finset (Fin m), R.card ≤ 2 ∧
      (∀ e ∈ T, R ⊆ e.val) ∧ (T : Set (Triple m)).PairwiseDisjoint (fun e => e.val \ R) := by
  have hlt : (3:ℕ).factorial * (k-1)^3 < H.card := by
    rw [show (3:ℕ).factorial = 6 by decide]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by decide : 3 ≠ 0)) (by decide)) h
  obtain ⟨T,hT,hk',R,hR,hr,hd⟩ := uniform 3 k H Subtype.val
    Subtype.val_injective.injOn (fun e _ => e.property) hlt hk
  exact ⟨T,hT,hk',R,by omega,hr,hd⟩

end GP.Sunflower
