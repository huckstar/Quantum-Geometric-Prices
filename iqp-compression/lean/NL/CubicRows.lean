import NL.Cubic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting exceptional arrays in the fourth and sixth Walsh moments

For a surviving tuple of columns, every wire row is even. A repeated nonconstant
row separates two positions from the rest (using either its ones or its zeros).
Cubic orthogonality forces the two columns to be equal. Thus in a surviving
tuple of distinct columns, every nonconstant wire row occurs only once.
-/

namespace GP.Nonlinear.Rows
open Finset
noncomputable section

variable {n p k : ℕ}

abbrev Tuple (n p k : ℕ) := Fin k → CPoint n p

def Valid (x : Tuple n p k) : Prop :=
  (∑ i, x i) = 0 ∧ ∀ t : CTrip n p, (∑ i, ∏ j ∈ t.val, cCoord (x i) j) = 0

def row (x : Tuple n p k) (a : CSite n p) (i : Fin k) := cCoord (x i) a

lemma eq_of_coord {x y : CPoint n p} (he : ∀ a, cCoord x a = cCoord y a) : x = y :=
  Prod.ext (Prod.ext (funext fun i => he (Sum.inl i))
    (funext fun i => he (Sum.inr (Sum.inl i)))) (funext fun i => he (Sum.inr (Sum.inr i)))

lemma row_zero {x : Tuple n p k} (h : Valid x) (a : CSite n p) : ∑ i, row x a i = 0 := by
  rcases a with i | (i|i)
  · have he := congrArg (fun q : CPoint n p => q.1.1 i) h.1
    simpa [row, cCoord, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using he
  · have he := congrArg (fun q : CPoint n p => q.1.2 i) h.1
    simpa [row, cCoord, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using he
  · have he := congrArg (fun q : CPoint n p => q.2 i) h.1
    simpa [row, cCoord, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using he

lemma repeated_orth {x : Tuple n p k} (h : Valid x) (a b : CSite n p) (hab : a ≠ b)
    (he : row x a = row x b) (c : CSite n p) :
    ∑ i, row x a i * row x c i = 0 := by
  have sq2 : ∀ z : ZMod 2, z * z = z := by decide
  by_cases hac : a = c
  · subst c; simpa only [sq2] using row_zero h a
  by_cases hbc : b = c
  · subst c; rw [← he]; simpa only [sq2] using row_zero h a
  have ht : ({a,b,c} : Finset (CSite n p)).card = 3 :=
    card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  let t : CTrip n p := ⟨{a,b,c}, mem_powersetCard.mpr ⟨subset_univ _,ht⟩⟩
  rw [← h.2 t]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ∏ j ∈ ({a,b,c} : Finset (CSite n p)), cCoord (x i) j
  rw [Finset.prod_insert (by simp [hab,hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton]
  change _ = row x a i * (row x b i * row x c i)
  rw [← he, ← mul_assoc, sq2]

lemma evensupport {u : Fin k → ZMod 2} (hk : k = 4 ∨ k = 6) (he : ∑ i, u i = 0)
    (hn : ∃ i j, u i ≠ u j) :
    let s := univ.filter fun i => u i = 1
    s.card = 2 ∨ sᶜ.card = 2 := by
  let s := univ.filter fun i => u i = 1
  change s.card = 2 ∨ sᶜ.card = 2
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hu : ∀ i, u i = if u i = 1 then 1 else 0 := by
    intro i
    rcases h01 (u i) with h|h <;> simp [h]
  have hcard : (s.card : ZMod 2) = 0 := by
    have hsum : (∑ i, u i) = ∑ _i ∈ s, (1:ZMod 2) := by
      unfold s
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun i _ => hu i)
    rw [hsum] at he
    simpa using he
  obtain ⟨i,j,hij⟩ := hn
  have hne : s.Nonempty ∧ sᶜ.Nonempty := by
    rcases h01 (u i) with hi|hi <;> rcases h01 (u j) with hj|hj
    · exact False.elim (hij (hi.trans hj.symm))
    · exact ⟨⟨j,by simp [s,hj]⟩,⟨i,by simp [s,hi]⟩⟩
    · exact ⟨⟨i,by simp [s,hi]⟩,⟨j,by simp [s,hj]⟩⟩
    · exact False.elim (hij (hi.trans hj.symm))
  have h1 := Finset.card_pos.mpr hne.1
  have h2 := Finset.card_pos.mpr hne.2
  have h3 := Finset.card_add_card_compl s
  rw [Fintype.card_fin] at h3
  by_contra hh
  have hcases : s.card = 1 ∨ s.card = 3 ∨ s.card = 5 := by omega
  rcases hcases with h|h|h <;> rw [h] at hcard <;> exact absurd hcard (by decide)

lemma repeated_constant {x : Tuple n p k} (hk : k = 4 ∨ k = 6) (h : Valid x)
    (hi : Function.Injective x) (a b : CSite n p) (hab : a ≠ b)
    (he : row x a = row x b) (i j : Fin k) : row x a i = row x a j := by
  by_contra hn
  let s := univ.filter fun i => row x a i = 1
  have hs (c : CSite n p) : ∑ r ∈ s, row x c r = 0 := by
    rw [← repeated_orth h a b hab he c]
    unfold s
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l _
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (row x a l) with hl|hl <;>
      simp [hl]
  have hsc (c : CSite n p) : ∑ r ∈ sᶜ, row x c r = 0 := by
    have ht := Finset.sum_add_sum_compl s (row x c)
    rw [hs c, zero_add, row_zero h c] at ht
    exact ht
  have ht : ∃ t : Finset (Fin k), t.card = 2 ∧ ∀ c, ∑ r ∈ t, row x c r = 0 := by
    rcases evensupport hk (row_zero h a) ⟨i,j,hn⟩ with e|e
    · exact ⟨s,e,hs⟩
    · exact ⟨sᶜ,e,hsc⟩
  obtain ⟨t, ht, hv⟩ := ht
  obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp ht
  apply huv
  apply hi
  apply eq_of_coord
  intro c
  have hc := hv c
  rw [Finset.sum_pair huv] at hc
  exact (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ hc

def store (x : Tuple n p k) (u : Fin k → ZMod 2) : Option (CSite n p) := by
  classical
  exact if h : ∃ a, row x a = u ∧ ∃ i j, u i ≠ u j then some h.choose else none

lemma store_spec {x : Tuple n p k} {u : Fin k → ZMod 2} {a : CSite n p}
    (h : store x u = some a) : row x a = u := by
  unfold store at h
  split at h
  next he =>
    have ha : he.choose = a := Option.some.inj h
    exact ha ▸ he.choose_spec.1
  next => contradiction

lemma store_at {x : Tuple n p k} (hk : k = 4 ∨ k = 6) (h : Valid x)
    (hi : Function.Injective x) (a : CSite n p)
    (hn : ∃ i j, row x a i ≠ row x a j) : store x (row x a) = some a := by
  unfold store
  split
  next he =>
    apply congrArg some
    by_contra hne
    obtain ⟨i,j,hij⟩ := hn
    apply hij
    exact repeated_constant hk h hi a he.choose (Ne.symm hne) he.choose_spec.1.symm i j
  next he => exact False.elim (he ⟨a,rfl,hn⟩)

lemma unique_tuple {x y : Tuple n p k} (hk : k = 4 ∨ k = 6)
    (hx : Valid x) (hxi : Function.Injective x)
    (hy : Valid y) (hyi : Function.Injective y)
    (i : Fin k) (h0 : x i = y i) (he : store x = store y) : x = y := by
  funext j
  apply eq_of_coord
  intro a
  change row x a j = row y a j
  by_cases h : row x a j = row x a i
  · by_cases h' : row y a j = row y a i
    · rw [h,h']
      exact congrArg (fun q => cCoord q a) h0
    · have hval := store_at hk hy hyi a ⟨j,i,h'⟩
      rw [← he] at hval
      exact congrFun (store_spec hval) j
  · have hval := store_at hk hx hxi a ⟨j,i,h⟩
    rw [he] at hval
    exact (congrFun (store_spec hval) j).symm

lemma card_points (n p : ℕ) : Fintype.card (CPoint n p) = 2^(n+2*p) := by
  simp [CPoint, CDir, ZMod.card, two_mul, pow_add, mul_assoc]

def sparse (n p k : ℕ) : Finset (Tuple n p k) := by
  classical
  exact univ.filter fun x => Valid x ∧ Function.Injective x

lemma mem_sparse (x : Tuple n p k) :
    x ∈ sparse n p k ↔ Valid x ∧ Function.Injective x := by
  classical
  simp [sparse]

lemma sparse_bound (n p : ℕ) (hk : k = 4 ∨ k = 6) :
    (sparse n p k).card ≤ Fintype.card (CPoint n p) * (n+2*p+1)^64 := by
  classical
  let i : Fin k := ⟨0,by omega⟩
  let c : ↥(sparse n p k) → CPoint n p × ((Fin k → ZMod 2) → Option (CSite n p)) :=
    fun x => (x.val i, store x.val)
  have hi : Function.Injective c := by
    intro x y he
    obtain ⟨hx,hxi⟩ := (mem_sparse x.val).mp x.property
    obtain ⟨hy,hyi⟩ := (mem_sparse y.val).mp y.property
    exact Subtype.ext (unique_tuple hk hx hxi hy hyi i (congrArg Prod.fst he)
      (congrArg Prod.snd he))
  have hc := Fintype.card_le_of_injective c hi
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      card_cSite, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
  refine hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_))
  rcases hk with rfl|rfl <;> decide

end
end GP.Nonlinear.Rows
