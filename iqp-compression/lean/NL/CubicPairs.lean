import NL.CubicRows

/-! # Pair removal and insertion for cubic spectra

An even moment is expanded over tuples of inputs. The fourth moment needs a
lower bound from the three pairings. In the sixth moment, a mate for position
zero leaves a valid four-tuple. When there is no such mate, removing any other
pair leaves a four-tuple of distinct inputs. This avoids counting the main
pairing contribution with excess multiplicity.
-/
namespace GP.Nonlinear.Rows
open Finset
noncomputable section
variable {n p k : ℕ}

def survivors (n p k : ℕ) : Finset (Tuple n p k) := by
  classical
  exact univ.filter Valid

lemma mem_survivors (x : Tuple n p k) :
    x ∈ survivors n p k ↔ Valid x := by
  classical
  simp [survivors]

def rest (x : Tuple n p (k+2)) (i : Fin (k+2)) (j : Fin (k+1)) : Tuple n p k :=
  fun l => x (i.succAbove (j.succAbove l))

def Paired (x : Tuple n p (k+2)) (i : Fin (k+2)) (j : Fin (k+1)) : Prop :=
  x i = x (i.succAbove j)

lemma some_pair {x : Tuple n p (k+2)} (h : ¬Function.Injective x) :
    ∃ i j, Paired x i j := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,j,he,hne⟩ := h
  rcases Fin.eq_self_or_eq_succAbove i j with e|⟨k,rfl⟩
  · exact False.elim (hne e.symm)
  exact ⟨i,k,he⟩

lemma rest_sum {x : Tuple n p (k+2)} {i : Fin (k+2)} {j : Fin (k+1)} (h : Paired x i j)
    {R : Type*} [AddCommMonoid R] (two : ∀ z : R, z + z = 0)
    (f : CPoint n p → R) :
    (∑ l, f (x l)) = ∑ l, f (rest x i j l) := by
  rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ j, ← add_assoc]
  rw [show f (x i) = f (x (i.succAbove j)) from congrArg f h, two, zero_add]
  rfl

lemma point_two (z : CPoint n p) : z + z = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  exact Prod.ext (Prod.ext (funext fun i => h (z.1.1 i)) (funext fun i => h (z.1.2 i)))
    (funext fun i => h (z.2 i))

lemma rest_valid {x : Tuple n p (k+2)} {i : Fin (k+2)} {j : Fin (k+1)} (h : Paired x i j) :
    Valid x ↔ Valid (rest x i j) := by
  have e₁ : (∑ l, x l) = ∑ l, rest x i j l := rest_sum h point_two id
  have e₂ (t : CTrip n p) :
      (∑ l, ∏ a ∈ t.val, cCoord (x l) a) = ∑ l, ∏ a ∈ t.val, cCoord (rest x i j l) a :=
    rest_sum h (show ∀ z : ZMod 2, z + z = 0 by decide)
      (fun u => ∏ a ∈ t.val, cCoord u a)
  simp only [Valid, e₁, e₂]

lemma valid_two {x : Tuple n p 2} (h : Valid x) : x 0 = x 1 := by
  have ho := h.1
  rw [Fin.sum_univ_two] at ho
  exact add_right_cancel (ho.trans (point_two (x 1)).symm)

lemma no_mate_four {x : Tuple n p 4} (hv : Valid x)
    {u : Fin 4} (h : ∀ r, x u = x r → u = r) :
    Function.Injective x := by
  by_contra hne
  obtain ⟨i,j,hij⟩ := some_pair hne
  have e := valid_two ((rest_valid hij).mp hv)
  have hu : u ≠ i := by
    rintro rfl
    exact Fin.ne_succAbove u j (h _ hij)
  obtain ⟨a,ha⟩ := (Fin.eq_self_or_eq_succAbove i u).resolve_left hu
  have hn : a ≠ j := by
    rintro rfl
    subst u
    exact Fin.succAbove_ne i a (h _ (Eq.symm hij))
  obtain ⟨b,hb⟩ := (Fin.eq_self_or_eq_succAbove j a).resolve_left hn
  subst u
  subst a
  have hi (c : Fin 2) (he : rest x i j b = rest x i j c) : b = c :=
    Fin.succAbove_right_injective (Fin.succAbove_right_injective (h _ he))
  rcases (show ∀ z : Fin 2, z = 0 ∨ z = 1 by decide) b with hb|hb
  · subst b; exact (by decide : (0 : Fin 2) ≠ 1) (hi 1 e)
  · subst b; exact (by decide : (1 : Fin 2) ≠ 0) (hi 0 e.symm)

lemma no_mate_six {x : Tuple n p 6} (hv : Valid x)
    (h : ∀ r, x 0 = x r → (0 : Fin 6) = r)
    {i : Fin 6} {j : Fin 5} (hij : Paired x i j) :
    Function.Injective (rest x i j) := by
  have hu : (0 : Fin 6) ≠ i := by
    rintro rfl
    exact Fin.ne_succAbove 0 j (h _ hij)
  obtain ⟨a,ha⟩ := (Fin.eq_self_or_eq_succAbove i 0).resolve_left hu
  have hn : a ≠ j := by
    rintro rfl
    have hh : x 0 = x i := (congrArg x ha).trans (Eq.symm hij)
    exact hu (h _ hh)
  obtain ⟨b,hb⟩ := (Fin.eq_self_or_eq_succAbove j a).resolve_left hn
  have he : (0 : Fin 6) = i.succAbove (j.succAbove b) := ha.trans (congrArg _ hb)
  apply no_mate_four ((rest_valid hij).mp hv) (u := b)
  intro c hc
  exact Fin.succAbove_right_injective (Fin.succAbove_right_injective
    (he.symm.trans (h _ ((congrArg x he).trans hc))))

def rebuild (i : Fin (k+2)) (j : Fin (k+1)) (v : CPoint n p) (x : Tuple n p k) :
    Tuple n p (k+2) :=
  Fin.insertNth i v (Fin.insertNth j v x)

lemma rebuild_paired (i : Fin (k+2)) (j : Fin (k+1)) (v : CPoint n p) (x : Tuple n p k) :
    Paired (rebuild i j v x) i j := by
  simp only [Paired, rebuild, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma rest_rebuild (i : Fin (k+2)) (j : Fin (k+1)) (v : CPoint n p) (x : Tuple n p k) :
    rest (rebuild i j v x) i j = x := by
  funext a
  simp only [rest, rebuild, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma rebuild_rest {x : Tuple n p (k+2)} {i : Fin (k+2)} {j : Fin (k+1)}
    (h : Paired x i j) : rebuild i j (x i) (rest x i j) = x := by
  funext l
  rcases Fin.eq_self_or_eq_succAbove i l with rfl|⟨a,rfl⟩
  · simp only [rebuild, Fin.insertNth_apply_same]
  rcases Fin.eq_self_or_eq_succAbove j a with rfl|⟨b,rfl⟩
  · simpa only [rebuild, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using
      (show x i = x (i.succAbove a) from h)
  · simp only [rebuild, Fin.insertNth_apply_succAbove, rest]


def linked (n p k : ℕ) : Finset (Tuple n p (k+2)) := by
  classical
  exact (survivors n p (k+2)).filter fun x => ∃ j : Fin (k+1), Paired x 0 j

lemma linked_card (n p k : ℕ) :
    (linked n p k).card ≤ (k+1) * Fintype.card (CPoint n p) * (survivors n p k).card := by
  classical
  let D := Fin (k+1) × CPoint n p × ↥(survivors n p k)
  let f : D → Tuple n p (k+2) := fun d => rebuild 0 d.1 d.2.1 d.2.2.val
  have hs : linked n p k ⊆ univ.image f := by
    intro x hx
    obtain ⟨hv, j, hj⟩ := mem_filter.mp hx
    have hy := (rest_valid hj).mp ((mem_survivors _).mp hv)
    exact mem_image.mpr ⟨(j,x 0,⟨rest x 0 j,(mem_survivors _).mpr hy⟩), mem_univ _, rebuild_rest hj⟩
  have hc : (linked n p k).card ≤ Fintype.card D :=
    (card_le_card hs).trans (card_image_le.trans_eq (card_univ))
  simpa [D, mul_assoc] using hc

lemma not_linked {x : Tuple n p (k+2)} (h : Valid x) (hh : x ∉ linked n p k) :
    ∀ j, x 0 = x j → (0 : Fin (k+2)) = j := by
  classical
  intro j he
  rcases Fin.eq_self_or_eq_succAbove 0 j with e|⟨a,rfl⟩
  · exact e.symm
  · exact False.elim (hh (mem_filter.mpr ⟨(mem_survivors _).mpr h, a, he⟩))

lemma survivors_two (n p : ℕ) :
    (survivors n p 2).card ≤ Fintype.card (CPoint n p) := by
  classical
  let f : ↥(survivors n p 2) → CPoint n p := fun x => x.val 0
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext j
    rcases (show ∀ z : Fin 2, z = 0 ∨ z = 1 by decide) j with rfl|rfl
    · exact he
    · exact (valid_two ((mem_survivors _).mp x.property)).symm.trans
        (he.trans (valid_two ((mem_survivors _).mp y.property)))
  simpa using Fintype.card_le_of_injective f hi

lemma survivors_four (n p : ℕ) :
    (survivors n p 4).card ≤ 3 * Fintype.card (CPoint n p)^2 +
      Fintype.card (CPoint n p) * (n+2*p+1)^64 := by
  classical
  have hc : survivors n p 4 ⊆ linked n p 2 ∪ sparse n p 4 := by
    intro x hx
    obtain h := (mem_survivors _).mp hx
    by_cases hl : x ∈ linked n p 2
    · exact mem_union_left _ hl
    · exact mem_union_right _ ((mem_sparse _).mpr ⟨h,no_mate_four h (not_linked h hl)⟩)
  apply (card_le_card hc).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ (sparse_bound _ _ (Or.inl rfl))
  rw [sq, ← mul_assoc]
  exact (linked_card n p 2).trans (Nat.mul_le_mul_left _ (survivors_two n p))

lemma six_arith (m k : ℕ) :
    (4+1)*m*(3*m^2 + m*k) + 6*(5*(m*(m*k))) ≤ 15*m^3 + 35*m^2*k :=
  le_of_eq (by ring)

lemma survivors_six (n p : ℕ) :
    (survivors n p 6).card ≤ 15 * Fintype.card (CPoint n p)^3 +
      35 * (Fintype.card (CPoint n p))^2 * (n+2*p+1)^64 +
      Fintype.card (CPoint n p) * (n+2*p+1)^64 := by
  classical
  let D := Fin 6 × Fin 5 × CPoint n p × ↥(sparse n p 4)
  let f : D → Tuple n p 6 := fun d => rebuild d.1 d.2.1 d.2.2.1 d.2.2.2.val
  have hc : survivors n p 6 ⊆ (linked n p 4 ∪ univ.image f) ∪ sparse n p 6 := by
    intro x hx
    have h := (mem_survivors _).mp hx
    by_cases hl : x ∈ linked n p 4
    · exact mem_union_left _ (mem_union_left _ hl)
    by_cases hi : Function.Injective x
    · exact mem_union_right _ ((mem_sparse _).mpr ⟨h,hi⟩)
    obtain ⟨i,j,hij⟩ := some_pair hi
    have hrest := (mem_sparse _).mpr ⟨(rest_valid hij).mp h,
      no_mate_six h (not_linked h hl) hij⟩
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(i,j,x i,⟨rest x i j,hrest⟩),mem_univ _,rebuild_rest hij⟩))
  apply (card_le_card hc).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ (sparse_bound _ _ (Or.inr rfl))
  apply (card_union_le _ _).trans
  have hlink := (linked_card n p 4).trans (Nat.mul_le_mul_left _ (survivors_four n p))
  have him : (univ.image f).card ≤ 6 * (5 * (Fintype.card (CPoint n p) *
      (Fintype.card (CPoint n p) * (n+2*p+1)^64))) := by
    refine (card_image_le.trans_eq card_univ).trans ?_
    unfold D
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    exact Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left
      (Fintype.card (CPoint n p)) (sparse_bound (k:=4) n p (Or.inl rfl))))
  apply (Nat.add_le_add hlink him).trans
  exact six_arith (Fintype.card (CPoint n p)) ((n+2*p+1)^64)

end
end GP.Nonlinear.Rows
