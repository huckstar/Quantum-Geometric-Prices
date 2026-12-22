import GeometricPriceLean.IQPCollision
import GeometricPriceLean.IQPFiberSupport

/-!
# Matchings of unread coefficients on an adaptive transcript

A cubic triple touches at most three incidence neighborhoods. Removing
them after each choice extracts a disjoint matching from the unread
coordinates. The query count is a rank count and repeated queries
do not shrink the unread set further.
-/

noncomputable section
namespace GP.Greedy
open GP.Cubic GP.Adaptive GP.Paths GP.FiberRows Finset Module
open scoped Classical

variable {m k : ℕ} {Y : Type*}

def queries : Strategy Bit (Tape m) Y → Tape m → List (Dual Bit (Tape m))
  | .leaf _, _ => []
  | .ask f next, x => f :: queries (next (f x)) x

def Coordinates (t : Strategy Bit (Tape m) Y) : Prop :=
  ∀ x, ∀ φ ∈ queries t x, ∃ e : Triple m, φ = LinearMap.proj e


/-- Selecting a triple and deleting its three incidence neighborhoods
removes at most 3 binom(m-1,2) triples, including the selected one. -/
theorem extract (H : Finset (Triple m)) (h : k * (3 * (m-1).choose 2) ≤ H.card)
    (hm : 3 ≤ m) :
    ∃ T : Finset (Triple m), T ⊆ H ∧ T.card = k ∧
      (↑T : Set (Triple m)).Pairwise (fun e f => Disjoint e.val f.val) := by
  induction k generalizing H with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    have hp : 0 < (m-1).choose 2 := Nat.choose_pos (by omega)
    obtain ⟨e,he⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) h)
    let through := fun i : Fin m => univ.filter (fun f : Triple m => i ∈ f.val)
    let W := e.val.biUnion through
    have hb : W.card ≤ 3 * (m-1).choose 2 := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_card_nsmul _ _ _ (fun i _ => GP.Fibers.incidence i)).trans_eq ?_
      rw [e.property, smul_eq_mul]
    have hh : k * (3 * (m-1).choose 2) ≤ (H \ W).card := by
      rw [Nat.succ_mul] at h
      exact le_trans (by omega) (le_card_sdiff W H)
    obtain ⟨T,hT,hk,hd⟩ := ih _ hh
    have hdis (f : Triple m) (hf : f ∈ T) : Disjoint e.val f.val := by
      apply disjoint_left.mpr
      intro i hie hif
      exact (mem_sdiff.mp (hT hf)).2
        (mem_biUnion.mpr ⟨i,hie,mem_filter.mpr ⟨mem_univ _,hif⟩⟩)
    have hne : e ∉ T := by
      intro h'
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.val.card by rw [e.property]; decide)
      exact disjoint_left.mp (hdis e h') hi hi
    refine ⟨insert e T, insert_subset he (hT.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_not_mem hne, hk]
    · rw [coe_insert]
      exact hd.insert (fun f hf _ => ⟨hdis f hf, (hdis f hf).symm⟩)

/-- The realized query span is exactly the span of the recorded list. -/
theorem space_eq (t : Strategy Bit (Tape m) Y) (x : Tape m) :
    t.space x = Submodule.span Bit {φ | φ ∈ queries t x} := by
  induction t with
  | leaf _ => simp [Strategy.space, queries]
  | ask f next ih =>
    rw [Strategy.space, queries, ih]
    rw [show {φ | φ ∈ f :: queries (next (f x)) x} =
        insert f {φ | φ ∈ queries (next (f x)) x} by ext; simp, Submodule.span_insert]

/-- Coordinates whose values are explicitly known from the transcript. -/
def seen (t : Strategy Bit (Tape m) Y) (x : Tape m) : Finset (Triple m) :=
  univ.filter (fun e => (LinearMap.proj e : Dual Bit (Tape m)) ∈ queries t x)

theorem mem_seen (t : Strategy Bit (Tape m) Y) (x : Tape m) (e : Triple m) :
    e ∈ seen t x ↔ (LinearMap.proj e : Dual Bit (Tape m)) ∈ queries t x := by simp [seen]

/-- Distinct coordinate forms are linearly independent, even as a
subset of the span of an arbitrary collection of linear queries. -/
theorem seen_le_rank (t : Strategy Bit (Tape m) Y) (x : Tape m) :
    (seen t x).card ≤ finrank Bit (t.space x) := by
  let f : ↥(seen t x) → t.space x := fun i => ⟨LinearMap.proj i.val, by
    rw [space_eq]
    exact Submodule.subset_span ((mem_seen t x i.val).mp i.property)⟩
  have hi : LinearIndependent Bit f := by
    apply LinearIndependent.of_comp (t.space x).subtype
    rw [linearIndependent_iff']
    intro s g he i hi
    have hx := LinearMap.congr_fun he (Pi.single i.val 1)
    rw [LinearMap.sum_apply, sum_eq_single i] at hx
    · change g i * (Pi.single i.val 1 : Tape m) i.val = 0 at hx
      simpa using hx
    · intro j _ hj
      change g j * (Pi.single i.val 1 : Tape m) j.val = 0
      rw [Pi.single_eq_of_ne (fun h => hj (Subtype.ext h)), mul_zero]
    · simp [hi]
  simpa only [Fintype.card_coe] using hi.fintype_card_le_finrank


/-- In the individual-query model the coordinate count and the linear
rank agree exactly, regardless of repetitions along the path. -/
theorem seen_eq_rank (t : Strategy Bit (Tape m) Y) (ht : Coordinates t) (x : Tape m) :
    (seen t x).card = finrank Bit (t.space x) := by
  refine le_antisymm (seen_le_rank t x) ?_
  let f := fun i : ↥(seen t x) => (LinearMap.proj i.val : Dual Bit (Tape m))
  have h : t.space x ≤ Submodule.span Bit (Set.range f) := by
    rw [space_eq]
    apply Submodule.span_le.mpr
    intro φ hφ
    obtain ⟨e,he⟩ := ht x φ hφ
    exact Submodule.subset_span ⟨⟨e,(mem_seen t x e).mpr (he ▸ hφ)⟩,he.symm⟩
  refine (Submodule.finrank_mono h).trans ?_
  rw [← Fintype.card_coe]
  exact finrank_range_le_card f

/-- Every shift supported on unread coefficients lies in the
annihilator of the actual path, so translating by it preserves all answers. -/
theorem coordinate_le (t : Strategy Bit (Tape m) Y) (ht : Coordinates t) (x : Tape m)
    (T : Finset (Triple m)) (hT : T ⊆ univ \ seen t x) :
    coordinate T ≤ (t.space x).dualCoannihilator := by
  intro d hd
  rw [space_eq, ← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
  intro φ hφ
  obtain ⟨e,he⟩ := ht x φ hφ
  subst φ
  exact mem_supported.mp hd e
    (fun he => (mem_sdiff.mp (hT he)).2 ((mem_seen t x e).mpr hφ))

theorem select (k : ℕ) (t : Strategy Bit (Tape m) Y) (ht : Coordinates t)
    (hm : 3 ≤ m)
    (hr : ∀ x, finrank Bit (t.space x) + k * (3 * (m-1).choose 2) ≤ m.choose 3)
    (x : Tape m) :
    ∃ T : Finset (Triple m), T.card = k ∧
      (↑T : Set (Triple m)).Pairwise (fun e f => Disjoint e.val f.val) ∧
      coordinate T ≤ (t.space x).dualCoannihilator := by
  have h : k * (3 * (m-1).choose 2) ≤ (univ \ seen t x).card := by
    have hc := card_sdiff_add_card_eq_card (subset_univ (seen t x))
    rw [card_univ, triple_card, seen_eq_rank t ht x] at hc
    have hx := hr x
    omega
  obtain ⟨T,hT,hk,hd⟩ := extract _ h hm
  exact ⟨T,hk,hd,coordinate_le t ht x T hT⟩

end GP.Greedy
