import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option

/-!
# Counting surviving cubic arrays

All arrays are labeled. Rows index the m binary coordinates and
columns index the t copies in the moment expansion. Throughout, an
orthogonal complement uses the binary dot product, not a positive
definite inner product.
-/

namespace GP.Counting
open Module Finset

abbrev F := ZMod 2
abbrev Site (m : ℕ) := Fin m → F
abbrev Columns (m t : ℕ) := Fin t → Site m
abbrev Row (t : ℕ) := Fin t → F
abbrev Rows (t : ℕ) := Submodule F (Row t)

variable {m t : ℕ}

def row (A : Columns m t) (i : Fin m) : Row t := fun s => A s i

def Survives (A : Columns m t) : Prop :=
  ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
    (∑ s, A s i * A s j * A s k) = 0

def Paired (A : Columns m t) : Prop := ∀ s, ∃! u, u ≠ s ∧ A u = A s

noncomputable section
open scoped Classical

/-- Bilinear pairing of rows. -/
def pairing : Row t →ₗ[F] Dual F (Row t) :=
  LinearMap.mk₂ F (fun u v => ∑ s, u s * v s)
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [mul_assoc, Finset.mul_sum])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum, mul_left_comm])

theorem pair_eval (u v : Row t) : pairing u v = ∑ s, u s * v s := rfl

def unit (s : Fin t) : Row t := fun j => if s = j then 1 else 0

@[simp] theorem unit_pair (s : Fin t) (v : Row t) : pairing (unit s) v = v s := by
  simp [pair_eval, unit, ite_mul]

theorem pairing_injective : Function.Injective (pairing (t := t)) := by
  intro u v heq
  funext s
  have h := LinearMap.congr_fun heq (unit s)
  simpa [pair_eval, unit, mul_ite] using h

theorem rank_row : finrank F (Row t) = t := by
  change finrank F (Fin t → F) = t
  rw [finrank_pi, Fintype.card_fin]

/-- A common subspace of the row spans of three disjoint groups. -/
def generated (A : Columns m t) (I : Finset (Fin m)) : Rows t :=
  Submodule.span F (row A '' (↑I : Set (Fin m)))

theorem row_mem (A : Columns m t) {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I) :
    row A i ∈ generated A I :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- Choose at most t input rows that span all the rows indexed by I. -/
theorem small_basis (A : Columns m t) (I : Finset (Fin m)) :
    ∃ J ⊆ I, J.card ≤ t ∧ generated A J = generated A I := by
  obtain ⟨b, hb, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq F (row A '' (↑I : Set (Fin m)))
  choose i hi he using hb
  refine ⟨univ.image i, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    exact hi k
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fin]
    exact (generated A I).finrank_le.trans_eq rank_row
  · unfold generated
    refine Eq.trans ?_ hspan
    apply congrArg (Submodule.span F)
    ext u
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨k, _, rfl⟩ := mem_image.mp hj
      exact ⟨k, (he k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨i k, mem_image_of_mem i (mem_univ k), he k⟩

/-- Extend the cubic condition from rows to two independent spans,
retaining an arbitrary original row in the first slot. -/
theorem product_zero {A : Columns m t} (hA : Survives A) {i : Fin m}
    {I J : Finset (Fin m)} (hi : i ∉ I) (hj : i ∉ J) (hd : Disjoint I J)
    {u v : Row t} (hu : u ∈ generated A I) (hv : v ∈ generated A J) :
    pairing (row A i * u) v = 0 := by
  refine Submodule.span_induction₂
    (p := fun u v _ _ => pairing (row A i * u) v = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
  · rintro _ _ ⟨j, hj', rfl⟩ ⟨k, hk', rfl⟩
    exact hA i j k (fun h => hi (h ▸ hj')) (fun h => hj (h ▸ hk'))
      (fun h => Finset.disjoint_left.mp hd hj' (h ▸ hk'))
  · intros; simp
  · intros; simp
  · intros; simp_all only [mul_add, map_add, LinearMap.add_apply, add_zero]
  · intros; simp_all only [map_add, add_zero]
  · intro c x y _ _ h
    rw [mul_smul_comm, map_smul, LinearMap.smul_apply, h, smul_zero]
  · intro c x y _ _ h
    rw [map_smul, h, smul_zero]

/-- A row subspace with the product-orthogonality property. -/
structure Core (A : Columns m t) (V : Rows t) : Prop where
  generated_le : V ≤ generated A univ
  trilinear : ∀ i, ∀ u ∈ V, ∀ v ∈ V, pairing (row A i * u) v = 0

theorem generated_mono (A : Columns m t) {I J : Finset (Fin m)} (h : I ⊆ J) :
    generated A I ≤ generated A J :=
  Submodule.span_mono (Set.image_mono (show (↑I : Set (Fin m)) ⊆ ↑J from h))

/-- Removing two successive row bases leaves at most 2t exceptional
rows and a subspace on which the cubic identities hold by linearity. -/
theorem extract_core {A : Columns m t} (hA : Survives A) :
    ∃ (E : Finset (Fin m)) (V : Rows t), E.card ≤ 2*t ∧
      (∀ i, i ∉ E → row A i ∈ V) ∧ Core A V := by
  obtain ⟨I, _, hI, eI⟩ := small_basis A univ
  obtain ⟨J, hJ, hJc, eJ⟩ := small_basis A (univ \ I)
  let K := univ \ (I ∪ J)
  have hk : K ⊆ univ \ I := by
    intro k h
    exact mem_sdiff.mpr ⟨mem_univ _, fun hi =>
      (mem_sdiff.mp h).2 (mem_union_left _ hi)⟩
  have gI : generated A K ≤ generated A I := by
    rw [eI]
    exact generated_mono A (subset_univ K)
  have gJ : generated A K ≤ generated A J := by
    rw [eJ]
    exact generated_mono A hk
  have dij : Disjoint I J := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hJ hj)).2 hi
  have dik : Disjoint I K := disjoint_left.mpr fun _ hi h => (mem_sdiff.mp (hk h)).2 hi
  have djk : Disjoint J K := disjoint_left.mpr fun _ hj h =>
    (mem_sdiff.mp h).2 (mem_union_right _ hj)
  refine ⟨I ∪ J, generated A K, ?_, ?_, generated_mono A (subset_univ K), ?_⟩
  · exact (card_union_le I J).trans (by omega)
  · intro i hi
    exact row_mem A (mem_sdiff.mpr ⟨mem_univ i, hi⟩)
  · intro i u hu v hv
    by_cases hi : i ∈ I
    · exact product_zero hA (disjoint_left.mp dij hi) (disjoint_left.mp dik hi)
        djk (gJ hu) hv
    by_cases hj : i ∈ J
    · exact product_zero hA hi (disjoint_left.mp djk hj) dik (gI hu) hv
    exact product_zero hA hi hj dij (gI hu) (gJ hv)

theorem bit (x : F) : x = 0 ∨ x = 1 := by
  have h := ZMod.val_lt x
  have h0 : x.val = 0 ∨ x.val = 1 := by omega
  rcases h0 with h | h
  · exact Or.inl ((ZMod.val_eq_zero _).mp h)
  · exact Or.inr (ZMod.val_injective 2 (by simpa using h))

theorem bit_sq (x : F) : x * x = x := by
  rcases bit x with h | h <;> simp [h]

variable {A : Columns m t} {V : Rows t}

theorem Core.orthogonal (h : Core A V) {u v : Row t} (hu : u ∈ V) (hv : v ∈ V) :
    pairing u v = 0 := by
  have hall : ∀ i : Fin m, pairing (row A i) v = 0 := by
    intro i
    have hd := h.trilinear i v hv v hv
    simpa only [pair_eval, Pi.mul_apply, mul_assoc, bit_sq] using hd
  refine Submodule.span_induction (p := fun z _ => pairing z v = 0)
    ?_ ?_ ?_ ?_ (h.generated_le hu)
  · rintro _ ⟨i, _, rfl⟩
    exact hall i
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro a x _ hx
    simp [hx]

theorem Core.map_le (h : Core A V) : V.map pairing ≤ V.dualAnnihilator := by
  rintro _ ⟨u, hu, rfl⟩
  exact (Submodule.mem_dualAnnihilator _).mpr (fun _ hv => h.orthogonal hu hv)

theorem pair_rank (V : Rows t) : finrank F ↥(V.map pairing) = finrank F V :=
  (Submodule.equivMapOfInjective pairing pairing_injective V).finrank_eq.symm

theorem Core.half (h : Core A V) : 2 * finrank F V ≤ t := by
  have hl := Submodule.finrank_mono h.map_le
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [rank_row] at he
  rw [pair_rank] at hl
  omega

theorem Core.of_orthogonal (h : Core A V) (hfull : 2 * finrank F V = t)
    {u : Row t} (hu : ∀ v ∈ V, pairing u v = 0) : u ∈ V := by
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [rank_row] at he
  have hm : V.map pairing = V.dualAnnihilator :=
    Submodule.eq_of_le_of_finrank_eq h.map_le (by rw [pair_rank]; omega)
  have hp : pairing u ∈ V.map pairing := hm.symm ▸ (Submodule.mem_dualAnnihilator _).mpr hu
  obtain ⟨z, hz, heq⟩ := hp
  exact pairing_injective heq ▸ hz

/-- A mask keeps the columns agreeing with s on all rows in I. -/
def mask (A : Columns m t) (s : Fin t) (I : Finset (Fin m)) : Row t :=
  fun j => if ∀ i ∈ I, A j i = A s i then 1 else 0

theorem mask_all (A : Columns m t) (s j : Fin t) :
    mask A s univ j = if A j = A s then 1 else 0 := by
  have h : (∀ i ∈ (univ : Finset (Fin m)), A j i = A s i) ↔ A j = A s :=
    ⟨fun e => funext fun i => e i (mem_univ _), fun e i _ => congrFun e i⟩
  simp only [mask, h]

/-- At full half rank, self-duality forces every equality-class indicator
into the surviving subspace. Multiplying by one row refines the mask. -/
theorem Core.mask_mem (h : Core A V) (hfull : 2 * finrank F V = t)
    (s : Fin t) (I : Finset (Fin m)) : mask A s I ∈ V := by
  induction I using Finset.induction_on with
  | empty =>
    refine h.of_orthogonal hfull ?_
    intro v hv
    have ho := h.orthogonal hv hv
    simpa [pair_eval, mask, bit_sq] using ho
  | @insert i I _ ih =>
    have hm : row A i * mask A s I ∈ V :=
      h.of_orthogonal hfull (h.trilinear i _ ih)
    rcases bit (A s i) with hi | hi
    · have he : mask A s (insert i I) = mask A s I - row A i * mask A s I := by
        funext j
        rcases bit (A j i) with hj | hj <;>
          simp [mask, row, hi, hj, Finset.forall_mem_insert]
      rw [he]
      exact V.sub_mem ih hm
    · have he : mask A s (insert i I) = row A i * mask A s I := by
        funext j
        rcases bit (A j i) with hj | hj <;>
          simp [mask, row, hi, hj, Finset.forall_mem_insert]
      rw [he]
      exact hm

theorem Core.agree (h : Core A V) {s j : Fin t} (he : A j = A s)
    {u : Row t} (hu : u ∈ V) : u j = u s := by
  refine Submodule.span_induction (p := fun z _ => z j = z s) ?_ ?_ ?_ ?_
    (h.generated_le hu)
  · rintro _ ⟨i, _, rfl⟩
    exact congrFun he i
  · rfl
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro a x _ hx
    simp [hx]

/-- Equality is rigid. Each occupied column value then occurs exactly
twice. This rules out both nonpairable arrays and repeated pair values. -/
theorem Core.paired (h : Core A V) (hfull : 2 * finrank F V = t) : Paired A := by
  intro s
  have hex : ∃ u, u ≠ s ∧ A u = A s := by
    by_contra! hn
    have he : mask A s univ = unit s := by
      funext j
      rw [mask_all]
      by_cases hjs : j = s
      · simp [hjs, unit]
      · simp [hn j hjs, unit, Ne.symm hjs]
    have hm := h.mask_mem hfull s univ
    rw [he] at hm
    have hz := h.orthogonal hm hm
    simp [unit_pair, unit] at hz
  obtain ⟨u, hne, he⟩ := hex
  refine ⟨u, ⟨hne, he⟩, ?_⟩
  have huu : unit s - unit u ∈ V := by
    refine h.of_orthogonal hfull ?_
    intro v hv
    rw [map_sub, LinearMap.sub_apply, unit_pair, unit_pair, h.agree he hv, sub_self]
  rintro j ⟨hjs, heq⟩
  by_contra hju
  have hboth := h.agree heq huu
  simp [unit, Ne.symm hjs, Ne.symm hju, hne] at hboth

/-- Store the indices and values of at most 2t exceptional rows,
k generators for the other rows and k binary coefficients per row. -/
abbrev Description (m t k : ℕ) :=
  (((Fin (2*t) → Option (Fin m)) × (Fin (2*t) → Row t)) × (Fin k → Row t)) ×
    (Fin m → Fin k → F)

def decode {k : ℕ} (d : Description m t k) : Columns m t :=
  fun s i => if h : ∃ j, d.1.1.1 j = some i then d.1.1.2 h.choose s
    else (∑ j, d.2 i j • d.1.2 j) s

/-- Padded list of exceptional row indices. -/
theorem store_positions (E : Finset (Fin m)) (hE : E.card ≤ 2*t) :
    ∃ pos : Fin (2*t) → Option (Fin m), ∀ i ∈ E, ∃ j, pos j = some i := by
  let pos (j : Fin (2*t)) : Option (Fin m) :=
    if hj : j.val < E.card then some (E.equivFin.symm ⟨j.val,hj⟩).val else none
  refine ⟨pos, ?_⟩
  intro i hi
  let j := E.equivFin ⟨i, hi⟩
  refine ⟨j.castLE hE, ?_⟩
  change (if hj : j.val < E.card then some (E.equivFin.symm ⟨j.val,hj⟩).val else none) = _
  rw [dif_pos j.isLt]
  exact congrArg some (congrArg Subtype.val (E.equivFin.symm_apply_apply ⟨i, hi⟩))

/-- A row space with dimension at most k has a spanning list of length k. -/
theorem store_generators (V : Rows t) {k : ℕ} (hk : finrank F V ≤ k) :
    ∃ b : Fin k → Row t, V ≤ Submodule.span F (Set.range b) := by
  have hex := Submodule.exists_fun_fin_finrank_span_eq F (V : Set (Row t))
  rw [Submodule.span_eq] at hex
  obtain ⟨f, _, hspan, _⟩ := hex
  let b (j : Fin k) := if hj : j.val < finrank F V then f ⟨j.val,hj⟩ else 0
  refine ⟨b, hspan.ge.trans (Submodule.span_mono ?_)⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨j.castLE hk, ?_⟩
  change (if hj : j.val < finrank F V then f ⟨j.val,hj⟩ else 0) = f j
  rw [dif_pos j.isLt]

theorem exists_description {k : ℕ} {E : Finset (Fin m)} (hE : E.card ≤ 2*t)
    (hmem : ∀ i, i ∉ E → row A i ∈ V) (hk : finrank F V ≤ k) :
    ∃ d : Description m t k, decode d = A := by
  obtain ⟨pos, hpos⟩ := store_positions E hE
  obtain ⟨b, hb⟩ := store_generators V hk
  have hcoeff : ∀ i, ∃ c : Fin k → F, i ∉ E → ∑ j, c j • b j = row A i := by
    intro i
    by_cases hi : i ∈ E
    · exact ⟨0, fun h => False.elim (h hi)⟩
    obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hb (hmem i hi))
    exact ⟨c, fun _ => e⟩
  choose c hc using hcoeff
  let val (j : Fin (2*t)) := (pos j).elim (0 : Row t) (row A)
  refine ⟨(((pos, val), b), c), ?_⟩
  funext s i
  dsimp only [decode]
  split
  · rename_i h
    unfold val
    rw [h.choose_spec]
    rfl
  · rename_i h
    rw [hc i (fun hi => h (hpos i hi))]
    rfl

def overhead (m t : ℕ) := ((m+1)^(2*t) * (2^t)^(2*t)) * (2^t)^t

theorem description_count (m t k : ℕ) (hk : k ≤ t) :
    Fintype.card (Description m t k) ≤ overhead m t * (2^m)^k := by
  simp only [Description, Row, F, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin, ZMod.card, overhead]
  rw [← Nat.pow_mul 2 k m, Nat.pow_mul' 2 k m]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by positivity) hk))

/-- Generic encoding bound for a set of arrays admitting such a core. -/
theorem count_with_core (S : Finset (Columns m t)) (k : ℕ) (hk : k ≤ t)
    (hex : ∀ A ∈ S, ∃ (E : Finset (Fin m)) (V : Rows t), E.card ≤ 2*t ∧
      (∀ i, i ∉ E → row A i ∈ V) ∧ finrank F V ≤ k) :
    S.card ≤ overhead m t * (2^m)^k := by
  let D : Finset (Description m t k) := univ
  have hsub : S ⊆ D.image decode := by
    intro A hA
    obtain ⟨E, V, hE, hmem, hrank⟩ := hex A hA
    obtain ⟨d, hd⟩ := exists_description hE hmem hrank
    exact mem_image.mpr ⟨d, mem_univ _, hd⟩
  refine ((card_le_card hsub).trans card_image_le).trans ?_
  rw [show D = univ from rfl, card_univ]
  exact description_count m t k hk

/-- Among survivors of even width, all exceptional arrays (including
repeated pair values) have a full factor 2^m saving in their count. -/
theorem even_count (m q : ℕ) (hq : 0 < q) :
    ((univ : Finset (Columns m (2*q))).filter (fun A => Survives A ∧ ¬ Paired A)).card ≤
      overhead m (2*q) * (2^m)^(q-1) := by
  apply count_with_core _ _ (by omega)
  intro A hA
  obtain ⟨hs, hbad⟩ := (mem_filter.mp hA).2
  obtain ⟨E, V, he, hm, hc⟩ := extract_core hs
  have hl := hc.half
  have hn : 2 * finrank F V ≠ 2*q := fun h => hbad (hc.paired h)
  exact ⟨E, V, he, hm, by omega⟩

/-- All survivors of odd width have at most q freely varying binary
coefficients per nonexceptional row. -/
theorem odd_count (m q : ℕ) :
    ((univ : Finset (Columns m (2*q+1))).filter Survives).card ≤
      overhead m (2*q+1) * (2^m)^q := by
  apply count_with_core _ _ (by omega)
  intro A hA
  obtain ⟨E, V, he, hm, hc⟩ := extract_core (mem_filter.mp hA).2
  have hl := hc.half
  exact ⟨E, V, he, hm, by omega⟩

end
end GP.Counting
