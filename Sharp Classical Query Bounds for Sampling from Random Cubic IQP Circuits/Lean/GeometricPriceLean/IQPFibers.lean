import GeometricPriceLean.IQPCounting
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Common-kernel fiber bound for cubic phases

The variables and triples are indexed by arbitrary finite types.
The support map w sends each coefficient index to its triple of
variables. The incidence bound D is the maximum number of triples
containing a given variable.
-/

namespace GP.Fibers
open Finset Module GP.Counting
noncomputable section
open scoped Classical

variable {ι E : Type} [Fintype ι] [Fintype E] 
variable (w : E → Finset ι) (U : Submodule F (E → F))

/-- Binary order on square-free monomials. -/
def code (S : Finset ι) : List ι → ℕ
  | [] => 0
  | i :: l => 2 * code S l + if i ∈ S then 1 else 0

def wt (S : Finset ι) := code S univ.toList

omit [Fintype ι] in
theorem code_union (S T : Finset ι) (l : List ι) :
    code (S ∪ T) l ≤ code S l + code T l := by
  induction l with
  | nil => simp [code]
  | cons i l ih =>
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      simp [code, hs, ht] <;> omega

omit [Fintype ι] in
theorem code_disjoint {S T : Finset ι} (h : Disjoint S T) (l : List ι) :
    code (S ∪ T) l = code S l + code T l := by
  induction l with
  | nil => simp [code]
  | cons i l ih =>
    by_cases hs : i ∈ S
    · have ht := disjoint_left.mp h hs
      simp [code, hs, ht, ih]
      omega
    · by_cases ht : i ∈ T <;> simp [code, hs, ht, ih] <;> omega

omit [Fintype ι] in
theorem code_eq {S T : Finset ι} {l : List ι} (h : code S l = code T l) :
    ∀ i ∈ l, i ∈ S ↔ i ∈ T := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [code] at h
    have htail : code S l = code T l := by split_ifs at h <;> omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · split_ifs at h <;> first | omega | tauto
    · exact ih htail j hm

theorem wt_inj : Function.Injective (wt (ι := ι)) := by
  intro S T h
  ext i
  exact code_eq h i (by simp)

theorem wt_pos {S : Finset ι} (h : S.Nonempty) : 0 < wt S := by
  have he (l : List ι) : code ∅ l = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [code, ih]
  exact Nat.pos_of_ne_zero fun hz => h.ne_empty (wt_inj (hz.trans (he _).symm))

/-- A pivot is the largest monomial of some nonzero equation in U. -/
def Leading (e : E) : Prop :=
  ∃ b ∈ U, b e = 1 ∧ ∀ f, f ≠ e → b f ≠ 0 → wt (w f) < wt (w e)

def pivots : Finset E := univ.filter (Leading w U)

theorem leading_exists (hw : Function.Injective w) (b : E → F) (hb : b ∈ U) (hne : b ≠ 0) :
    ∃ e ∈ pivots w U, b e ≠ 0 := by
  have hsup : (univ.filter (fun e => b e ≠ 0)).Nonempty := by
    by_contra h
    exact hne (funext fun i => by
      by_contra hn
      exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
  obtain ⟨e, he, hm⟩ := exists_max_image _ (fun f => wt (w f)) hsup
  have hbe := (mem_filter.mp he).2
  refine ⟨e, mem_filter.mpr ⟨mem_univ _, b, hb, (bit (b e)).resolve_left hbe, ?_⟩, hbe⟩
  intro f hf hn
  exact lt_of_le_of_ne (hm f (mem_filter.mpr ⟨mem_univ _, hn⟩))
    (fun h => hf (hw (wt_inj h)))

/-- Restriction to the possible leading coordinates is injective on U. -/
theorem rank_le_pivots (hw : Function.Injective w) :
    finrank F U ≤ (pivots w U).card := by
  let p : U →ₗ[F] (↥(pivots w U) → F) :=
    (LinearMap.funLeft F F (Subtype.val : ↥(pivots w U) → E)).comp U.subtype
  have hi : Function.Injective p := by
    intro a b h
    apply Subtype.ext
    by_contra hn
    obtain ⟨e, he, hne⟩ := leading_exists w U hw (a.val-b.val)
      (U.sub_mem a.property b.property) (sub_ne_zero.mpr hn)
    exact hne (sub_eq_zero.mpr (congrFun h ⟨e, he⟩))
  simpa only [finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hi

/-- Extract disjoint pivots by taking a maximum matching. -/
theorem pack (hw : Function.Injective w) (hthree : ∀ e, (w e).card = 3)
    {D : ℕ} (hD : ∀ i : ι, (univ.filter (fun e => i ∈ w e)).card ≤ D) :
    ∃ T ⊆ pivots w U, (↑T : Set E).PairwiseDisjoint w ∧
      finrank F U ≤ T.card * (3 * D) := by
  let P := pivots w U
  let candidates := P.powerset.filter fun T : Finset E => (↑T : Set E).PairwiseDisjoint w
  have hne : candidates.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp
  obtain ⟨T, hT, hm⟩ := exists_max_image candidates card hne
  obtain ⟨hsub, hd⟩ := mem_filter.mp hT
  have htp := mem_powerset.mp hsub
  refine ⟨T, htp, hd, ?_⟩
  let through (i : ι) := univ.filter (fun e => i ∈ w e)
  have cover : P ⊆ (T.biUnion w).biUnion through := by
    intro e he
    by_contra hn
    have hdis (f) (hf : f ∈ T) : Disjoint (w e) (w f) := by
      refine disjoint_left.mpr ?_
      intro i hie hif
      exact hn (mem_biUnion.mpr ⟨i, mem_biUnion.mpr ⟨f, hf, hif⟩,
        mem_filter.mpr ⟨mem_univ _, hie⟩⟩)
    have hnot : e ∉ T := by
      intro h
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (w e).card by rw [hthree]; decide)
      exact disjoint_left.mp (hdis e h) hi hi
    have hc : insert e T ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he htp), ?_⟩
      rw [coe_insert]
      exact hd.insert fun f hf _ => hdis f hf
    have hx := hm _ hc
    rw [card_insert_of_not_mem hnot] at hx
    omega
  refine (rank_le_pivots w U hw).trans ((card_le_card cover).trans
    (card_biUnion_le.trans ?_))
  refine (sum_le_card_nsmul _ _ D (fun i _ => hD i)).trans_eq ?_
  simp [card_biUnion hd, hthree, Nat.mul_assoc]

/-- Monomials left after reducing by the chosen pivots. -/
def allowed (T : Finset E) := univ.filter (fun S : Finset ι => ∀ e ∈ T, ¬ w e ⊆ S)

/-- Restriction to each disjoint triple has only seven choices. All
other variables remain unrestricted. -/
theorem allowed_card (T : Finset E) (hd : (↑T : Set E).PairwiseDisjoint w)
    (hthree : ∀ e, (w e).card = 3) :
    (allowed w T).card * 8^T.card ≤ 7^T.card * 2^(Fintype.card ι) := by
  let R := univ \ T.biUnion w
  let choices (e : T) := (w e.val).powerset.erase (w e.val)
  let out := (e : T) → ↥(choices e)
  let split : ↥(allowed w T) → out × ↥(R.powerset) := fun S =>
    (fun e => ⟨S.val ∩ w e.val, mem_erase.mpr ⟨
      fun h => (mem_filter.mp S.property).2 e.val e.property
        (by rw [← h]; exact inter_subset_left),
      mem_powerset.mpr inter_subset_right⟩⟩,
      ⟨S.val ∩ R, mem_powerset.mpr inter_subset_right⟩)
  have hi : Function.Injective split := by
    intro S S' h
    apply Subtype.ext
    ext i
    by_cases hmem : i ∈ T.biUnion w
    · obtain ⟨e, he, hie⟩ := mem_biUnion.mp hmem
      have eq : S.val ∩ w e = S'.val ∩ w e :=
        congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨e, he⟩)
      simpa [hie] using (show i ∈ S.val ∩ w e ↔ i ∈ S'.val ∩ w e from eq ▸ Iff.rfl)
    · have hr : i ∈ R := mem_sdiff.mpr ⟨mem_univ _, hmem⟩
      have eq : S.val ∩ R = S'.val ∩ R := congrArg Subtype.val (congrArg Prod.snd h)
      simpa [hr] using (show i ∈ S.val ∩ R ↔ i ∈ S'.val ∩ R from eq ▸ Iff.rfl)
  have hc := Fintype.card_le_of_injective split hi
  have h7 (e : T) : (choices e).card = 7 := by
    unfold choices
    rw [card_erase_of_mem (mem_powerset.mpr (Subset.rfl)), card_powerset, hthree]
    rfl
  simp only [out, Fintype.card_coe, Fintype.card_prod, Fintype.card_pi,
    h7, Finset.prod_const, card_univ, card_powerset] at hc
  have hs : R.card + 3 * T.card = Fintype.card ι := by
    have h := card_sdiff_add_card_eq_card (subset_univ (T.biUnion w))
    simpa [R, card_biUnion hd, hthree, Nat.mul_comm] using h
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  rw [Nat.mul_assoc, ← hs, pow_add, pow_mul]
  rfl

/-- Evaluation of the homogeneous cubic with coefficient vector b. -/
def evaluate (x : ι → F) (b : E → F) := ∑ e, b e * ∏ i ∈ w e, x i

def fiber (c : U → F) : Finset (ι → F) :=
  univ.filter (fun x => ∀ b : U, evaluate w x b.val = c b)

variable (X : Finset (ι → F))

def mon (S : Finset ι) : X → F := fun x => ∏ i ∈ S, x.val i

theorem prod_bit (x : ι → F) (S : Finset ι) :
    (∏ i ∈ S, x i) = if ∀ i ∈ S, x i = 1 then 1 else 0 := by
  split
  · exact prod_eq_one ‹_›
  · rename_i h
    push_neg at h
    obtain ⟨i, hi, hx⟩ := h
    exact prod_eq_zero hi ((bit (x i)).resolve_right hx)

theorem mon_union (S T : Finset ι) :
    mon X (S ∪ T) = mon X S * mon X T := by
  funext x
  simp only [mon, Pi.mul_apply, prod_bit, Finset.forall_mem_union]
  split_ifs <;> simp_all

/-- Each pivot equation expresses every multiple of its leading
monomial in terms of strictly smaller monomials. -/
theorem reduce_monomials (hthree : ∀ e, (w e).card = 3) (c : U → F)
    (T : Finset E) (ht : T ⊆ pivots w U) :
    ∀ S, mon (fiber w U c) S ∈ Submodule.span F
      (mon (fiber w U c) '' (↑(allowed w T) : Set (Finset ι))) := by
  let Y := fiber w U c
  let H := Submodule.span F (mon Y '' (↑(allowed w T) : Set (Finset ι)))
  suffices hr : ∀ S, mon Y S ∈ H from hr
  intro S
  induction S using (measure (wt (ι := ι))).wf.induction with
  | h S ih =>
    change ∀ T, wt T < wt S → mon Y T ∈ H at ih
    by_cases hs : S ∈ allowed w T
    · exact Submodule.subset_span ⟨S, hs, rfl⟩
    have hex : ∃ e ∈ T, w e ⊆ S := by
      by_contra! h
      exact hs (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨e, he, hw⟩ := hex
    obtain ⟨b, hb, hbe, hlead⟩ := (mem_filter.mp (ht he)).2
    let D := S \ w e
    have hwgt : wt S = wt (w e) + wt D := by
      have h := code_disjoint (disjoint_sdiff (s := w e) (t := S)) univ.toList
      rw [union_sdiff_of_subset hw] at h
      exact h
    have hd : wt D < wt S := by
      have hp := wt_pos (S := w e) (card_pos.mp (by rw [hthree]; decide))
      omega
    let term (f : E) := b f • mon Y (w f ∪ D)
    have hlower : ∑ f ∈ univ.erase e, term f ∈ H := by
      apply sum_mem
      intro f hf
      by_cases hb0 : b f = 0
      · simp [term, hb0]
      have hsmall := hlead f (mem_erase.mp hf).1 hb0
      have hwt : wt (w f ∪ D) ≤ wt (w f) + wt D := code_union _ _ _
      exact H.smul_mem _ (ih _ (by omega))
    have heq : ∑ f, term f = c ⟨b,hb⟩ • mon Y D := by
      funext x
      have hxx : evaluate w x.val b = c ⟨b,hb⟩ :=
        (mem_filter.mp x.property).2 ⟨b,hb⟩
      rw [sum_apply, Pi.smul_apply, smul_eq_mul, ← hxx, evaluate, sum_mul]
      exact sum_congr rfl fun f _ => by
        unfold term
        rw [mon_union, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
          ← mul_assoc]
        rfl
    have hmain : term e = mon Y S := by
      unfold term D
      rw [union_sdiff_of_subset hw, hbe, one_smul]
    rw [← sum_erase_add _ _ (mem_univ e), hmain] at heq
    exact (H.add_mem_iff_right hlower).mp (heq.symm ▸ H.smul_mem _ (ih D hd))

/-- The unrestricted monomials span every function on every subset
of the Boolean cube. We construct the singleton indicators explicitly. -/
theorem interpolation : Submodule.span F (Set.range (mon X)) = ⊤ := by
  let H := Submodule.span F (Set.range (mon X))
  have hmon (S : Finset ι) : mon X S ∈ H := Submodule.subset_span ⟨S, rfl⟩
  have hmul (i : ι) (u : X → F) (hu : u ∈ H) : mon X {i} * u ∈ H := by
    refine Submodule.span_induction (p := fun v _ => mon X {i} * v ∈ H)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨S,rfl⟩
      rw [← mon_union]
      exact hmon _
    · simp
    · intro a b _ _ ha hb
      rw [mul_add]
      exact H.add_mem ha hb
    · intro c a _ ha
      rw [mul_smul_comm]
      exact H.smul_mem _ ha
  let ind (x : X) (S : Finset ι) : X → F := fun y =>
    if ∀ i ∈ S, y.val i = x.val i then 1 else 0
  have hind (x : X) (S : Finset ι) : ind x S ∈ H := by
    induction S using Finset.induction_on with
    | empty =>
      have he : ind x ∅ = mon X ∅ := by funext y; simp [ind, mon]
      exact he.symm ▸ hmon ∅
    | @insert i S _ ih =>
      have h := hmul i _ ih
      rcases bit (x.val i) with hi | hi
      · have he : ind x (insert i S) = ind x S - mon X {i} * ind x S := by
          funext y
          rcases bit (y.val i) with hy | hy <;>
            simp [ind, mon, hi, hy, forall_mem_insert]
        rw [he]
        exact H.sub_mem ih h
      · have he : ind x (insert i S) = mon X {i} * ind x S := by
          funext y
          rcases bit (y.val i) with hy | hy <;>
            simp [ind, mon, hi, hy, forall_mem_insert]
        exact he.symm ▸ h
  apply top_unique
  intro f _
  have heq : f = ∑ x : X, f x • ind x univ := by
    funext y
    rw [sum_apply, sum_eq_single_of_mem y (mem_univ _)]
    · simp [ind]
    · intro x _ hxy
      have hnot : ¬ ∀ i ∈ (univ : Finset ι), y.val i = x.val i :=
        fun h => hxy (Subtype.ext (funext fun i => (h i (mem_univ i)).symm))
      simp only [ind, Pi.smul_apply, if_neg hnot, smul_zero]
  rw [heq]
  exact sum_mem fun x _ => H.smul_mem _ (hind x _)

/-- Boolean interpolation bounds the dimension of all functions on a
fiber by the number of surviving monomials. -/
theorem fiber_card_le (hthree : ∀ e, (w e).card = 3) (c : U → F)
    (T : Finset E) (ht : T ⊆ pivots w U) :
    (fiber w U c).card ≤ (allowed w T).card := by
  let Y := fiber w U c
  let G := allowed w T
  have he : Submodule.span F (mon Y '' (↑G : Set (Finset ι))) = ⊤ := by
    apply top_unique
    rw [← interpolation Y]
    apply Submodule.span_le.mpr
    rintro _ ⟨S, rfl⟩
    exact reduce_monomials w U hthree c T ht S
  have h := finrank_span_le_card (R := F) (mon Y '' (↑G : Set (Finset ι)))
  rw [he, finrank_top, finrank_pi, Fintype.card_coe, Set.toFinset_image] at h
  refine h.trans (card_image_le.trans_eq ?_)
  exact (Set.toFinset_card _).trans (Fintype.card_coe G)

/-- Every vector of prescribed evaluations, feasible or otherwise,
defines a fiber of density at most (7/8)^(dim U / (3 D)). -/
theorem fiber_density (hw : Function.Injective w) (hthree : ∀ e, (w e).card = 3)
    {D : ℕ} (hd : 0 < D) (hD : ∀ i : ι, (univ.filter (fun e => i ∈ w e)).card ≤ D)
    (c : U → F) :
    ((fiber w U c).card : ℝ) / 2^(Fintype.card ι) ≤
      (7/8 : ℝ) ^ ((finrank F U : ℝ) / (3 * (D : ℝ))) := by
  obtain ⟨T, ht, hp, hk⟩ := pack w U hw hthree hD
  have hbound := (Nat.mul_le_mul_right (8 ^ T.card) (fiber_card_le w U hthree c T ht)).trans
    (allowed_card w T hp hthree)
  have hexp : (finrank F U : ℝ) / (3 * (D : ℝ)) ≤ T.card := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hk
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 7/8)
    (by norm_num) hexp)
  rw [Real.rpow_natCast, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hbound

end
end GP.Fibers
