import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# Encoding linear families of matrices from many low-rank slices

All ranks and all spans below are binary.  A large collection of low-rank directions
spans a subspace of codimension at most twelve.  Rather than assuming that the
directions agree for all pairs, the proof records the actual directions for each
member of the list relative to a reference.  It stores twelve unrestricted slices
to handle a complement.  This works even without alternation of the tensor.
-/

namespace GP.Nonlinear

open Module Submodule

abbrev CDir (n : ℕ) := Fin n → ZMod 2
abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) (ZMod 2)

namespace Slices

variable {n r : ℕ}

/-- A padded list of generators can be made to have any length above the rank. -/
lemma generators (s : Set (CDir n)) (hr : finrank (ZMod 2) (span (ZMod 2) s) ≤ r) :
    ∃ v : Fin r → CDir n, (∀ i, v i ∈ s ∨ v i = 0) ∧
      span (ZMod 2) (Set.range v) = span (ZMod 2) s := by
  classical
  obtain ⟨u, hu, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) s
  let d := finrank (ZMod 2) (span (ZMod 2) s)
  let v : Fin r → CDir n := fun i => if h : i.val < d then u ⟨i.val,h⟩ else 0
  have hv : ∀ i, v i ∈ s ∨ v i = 0 := by
    intro i
    dsimp only [v]
    split
    · exact Or.inl (hu _)
    · exact Or.inr rfl
  refine ⟨v, hv, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩
    rcases hv i with h | h
    · exact Submodule.subset_span h
    · rw [h]
      exact zero_mem _
  · rw [← hspan]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hr⟩, ?_⟩
    dsimp only [v]
    rw [dif_pos (show i.val < d from i.isLt)]

/-- A rank-at-most-r slice can be represented by two lists of r·n binary entries. -/
abbrev Factors (n r : ℕ) := (Fin r → CDir n) × (Fin n → CDir r)

def decodeFactors (f : Factors n r) : CMat n :=
  Matrix.of fun i j => (∑ k, f.2 j k • f.1 k) i

lemma factors (M : CMat n) (hr : M.rank ≤ r) :
    ∃ f : Factors n r, decodeFactors f = M := by
  rw [Matrix.rank_eq_finrank_span_cols] at hr
  obtain ⟨v, -, hv⟩ := generators (Set.range M.col) hr
  have hc : ∀ j : Fin n, ∃ c : CDir r, ∑ i, c i • v i = M.col j := by
    intro j
    apply (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
    rw [hv]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose c hc using hc
  refine ⟨(v, c), ?_⟩
  ext i j
  exact congrFun (hc j) i

lemma directions (A : Finset (CDir n)) (hc : 2^n ≤ 3000 * A.card) :
    ∃ u : Fin n → CDir n, ∃ v : Fin 12 → CDir n,
       (∀ i, u i ∈ A ∨ u i = 0) ∧
       span (ZMod 2) (Set.range u ∪ Set.range v) = ⊤ := by
  classical
  let U := span (ZMod 2) (A : Set (CDir n))
  have hcard : A.card ≤ 2 ^ finrank (ZMod 2) U := by
    let incl : A → U := fun a => ⟨a, Submodule.subset_span a.property⟩
    have hi : Function.Injective incl := by
      intro x y h
      exact Subtype.ext (congrArg (fun a : U => (a : CDir n)) h)
    have hle := Fintype.card_le_of_injective incl hi
    have hu : Fintype.card U = 2 ^ finrank (ZMod 2) U := by
      rw [Module.card_fintype (Module.finBasis (ZMod 2) U), ZMod.card, Fintype.card_fin]
    rw [Fintype.card_coe, hu] at hle
    exact hle
  have hdim : n ≤ 12 + finrank (ZMod 2) U := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact hc.trans (Nat.mul_le_mul (by decide : 3000 ≤ 2^12) hcard)
  obtain ⟨V, hV⟩ := Submodule.exists_isCompl U
  have hsum := Submodule.finrank_add_eq_of_isCompl hV
  rw [show finrank (ZMod 2) (CDir n) = n by
       simp [CDir, Module.finrank_pi]] at hsum
  have hu : finrank (ZMod 2) U ≤ n := by omega
  have hv : finrank (ZMod 2) V ≤ 12 := by omega
  obtain ⟨u, hu', hs⟩ := generators (A : Set (CDir n)) hu
  obtain ⟨v, -, ht⟩ := generators (V : Set (CDir n)) (r := 12) (by rw [Submodule.span_eq]; exact hv)
  refine ⟨u,v,hu',?_⟩
  rw [Submodule.span_union, hs, ht, Submodule.span_eq]
  exact hV.sup_eq_top

abbrev Record (n p : ℕ) :=
  (Fin n → CDir n) × (Fin n → Factors n (100*p)) ×
  (Fin 12 → CDir n) × (Fin 12 → Fin n → CDir n)

lemma record_card (n p : ℕ) :
    Fintype.card (Record n p) = 2^(n^2 + 200*p*n^2 + 12*n + 12*n^2) := by
  simp only [Record, Factors, CDir, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, ← pow_mul, ← pow_add]
  congr 1
  ring

def Represents {p : ℕ} (f : CDir n →ₗ[ZMod 2] CMat n) (c : Record n p) : Prop :=
  span (ZMod 2) (Set.range c.1 ∪ Set.range c.2.2.1) = ⊤ ∧
  (∀ i, decodeFactors (c.2.1 i) = f (c.1 i)) ∧
  (∀ i, ∀ j k, c.2.2.2 i j k = f (c.2.2.1 i) j k)

lemma exists_record {p : ℕ} (f : CDir n →ₗ[ZMod 2] CMat n)
    (h : ∃ A : Finset (CDir n), 2^n ≤ 3000 * A.card ∧ ∀ a ∈ A, (f a).rank < 100*p) :
    ∃ c : Record n p, Represents f c := by
  classical
  obtain ⟨A, hA, hlow⟩ := h
  obtain ⟨u,v,hu,hspan⟩ := directions A hA
  have hfac (i : Fin n) : ∃ g : Factors n (100*p), decodeFactors g = f (u i) := by
    apply factors
    rcases hu i with h'|h'
    · exact (hlow _ h').le
    · rw [h', map_zero, Matrix.rank_zero]
      exact Nat.zero_le _
  choose g hg using hfac
  exact ⟨(u, g, v, fun i j k => f (v i) j k), hspan, hg, fun _ _ _ => rfl⟩

lemma unique {p : ℕ} {f g : CDir n →ₗ[ZMod 2] CMat n} {c : Record n p}
    (hf : Represents f c) (hg : Represents g c) : f = g := by
  apply LinearMap.ext_on hf.1
  rintro a (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact (hf.2.1 i).symm.trans (hg.2.1 i)
  · ext j k
    exact (hf.2.2 i j k).symm.trans (hg.2.2 i j k)

end Slices

/-- A finite list of different tensors with pairwise low-rank slices in at least
one direction per three thousand has subcubic description length when p = o(n). -/
theorem tensor_list_bound {ι : Type*} {n p : ℕ} (s : Finset ι)
    (T : ι → CDir n →ₗ[ZMod 2] CMat n)
    (inj : Set.InjOn T (↑s : Set ι))
    (hgood : ∀ x ∈ s, ∀ y ∈ s, ∃ A : Finset (CDir n),
       2^n ≤ 3000 * A.card ∧ ∀ a ∈ A, ((T x - T y) a).rank < 100*p) :
    s.card ≤ 2^(n^2 + 200*p*n^2 + 12*n + 12*n^2) := by
  classical
  rcases s.eq_empty_or_nonempty with hs|⟨y,hy⟩
  · rw [hs, Finset.card_empty]; exact Nat.zero_le _
  have hx (x : s) : ∃ c : Slices.Record n p, Slices.Represents (T x - T y) c :=
    Slices.exists_record _ (hgood x x.property y hy)
  choose code hcode using hx
  have hi : Function.Injective code := by
    intro a b h
    have ha := hcode a
    rw [h] at ha
    exact Subtype.ext (inj a.property b.property (sub_left_inj.mp (Slices.unique ha (hcode b))))
  simpa only [Fintype.card_coe, Slices.record_card] using Fintype.card_le_of_injective code hi

end GP.Nonlinear
