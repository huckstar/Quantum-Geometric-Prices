import NL.SpectralGauss
import NL.Cubic

/-! The polar form of a cubic directional derivative is alternating. We use
    actual binary phases on the split wire coordinates, allowing any fixed
    public phase with vanishing third polarization. -/
open LinearMap Module
open scoped BigOperators Classical
namespace GP.Nonlinear.SpectralCubic
noncomputable section
local notation "k" => ZMod 2
variable {n p : ℕ}

def d3 {V : Type*} [AddCommGroup V] (F : V → k) (h x y : V) : k :=
  ((F (x+y+h) - F (x+y)) - (F (x+h) - F x)) -
    (F (y+h) - F y) + (F h - F 0)

def Public {V : Type*} [AddCommGroup V] (F : V → k) : Prop :=
  ∀ h x y, d3 F h x y = 0

theorem public_zero {V : Type*} [AddCommGroup V] : Public (0 : V → k) := by
  simp [Public,d3]

lemma coord_add (x y : CPoint n p) (i : CSite n p) :
    cCoord (x+y) i = cCoord x i + cCoord y i := by
  rcases i with i|i|i <;> rfl

lemma coord_zero (i : CSite n p) : cCoord 0 i = 0 := by
  rcases i with i|i|i <;> rfl

def coordMap (i : CSite n p) : CPoint n p →ₗ[k] k where
  toFun x := cCoord x i
  map_add' x y := coord_add _ _ _
  map_smul' a x := by rcases i with i|i|i <;> rfl

def basisPoint (i : CSite n p) : CPoint n p :=
  (((fun j => if i = Sum.inl j then 1 else 0),
    (fun j => if i = Sum.inr (Sum.inl j) then 1 else 0)),
    (fun j => if i = Sum.inr (Sum.inr j) then 1 else 0))

lemma coord_basis (i j : CSite n p) :
    cCoord (basisPoint i) j = if i=j then 1 else 0 := by
  rcases j with j|j|j <;> rfl

lemma point_ext {x y : CPoint n p} (h : ∀ i, cCoord x i = cCoord y i) : x = y :=
  Prod.ext (Prod.ext (funext fun i => h (Sum.inl i))
    (funext fun i => h (Sum.inr (Sum.inl i)))) (funext fun i => h (Sum.inr (Sum.inr i)))

lemma coords_sum (x : CPoint n p) :
    ∑ i, cCoord x i • basisPoint i = x := by
  apply point_ext
  intro j
  change (coordMap j) _ = cCoord x j
  rw [map_sum]
  simp only [map_smul, show ∀ i, coordMap j (basisPoint i) =
      if i=j then 1 else 0 from fun i => coord_basis _ _, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Fintype.sum_ite_eq' j _

lemma pivot {h : CPoint n p} (hn : h ≠ 0) : ∃ i, cCoord h i = 1 := by
  by_contra hp
  apply hn
  apply point_ext
  intro i
  rw [coord_zero]
  exact (show ∀ a : k, a ≠ 1 → a = 0 by decide) _ (fun he => hp ⟨i,he⟩)

def term (t : CTrip n p) (x : CPoint n p) : k := ∏ j ∈ t.val, cCoord x j

lemma term_triple (t : CTrip n p) {i j l : CSite n p} (h : t.val = {i,j,l})
    (x : CPoint n p) :
    term t x = cCoord x i * (cCoord x j * cCoord x l) := by
  have ht := (Finset.mem_powersetCard.mp t.property).2
  rw [h] at ht
  have ij : i ≠ j := by
    rintro rfl
    rw [Finset.insert_idem] at ht
    exact (by decide : ¬ 3 ≤ 2) (ht ▸ Finset.card_le_two)
  have il : i ≠ l := by
    rintro rfl
    rw [Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at ht
    exact (by decide : ¬ 3 ≤ 2) (ht ▸ Finset.card_le_two)
  have jl : j ≠ l := by
    rintro rfl
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at ht
    exact (by decide : ¬ 3 ≤ 2) (ht ▸ Finset.card_le_two)
  unfold term
  rw [h, Finset.prod_insert (by simp [ij,il]), Finset.prod_insert (by simp [jl]),
      Finset.prod_singleton]

lemma d3_term (t : CTrip n p) {i j l : CSite n p} (he : t.val = {i,j,l})
    (h x y : CPoint n p) :
    d3 (term t) h x y =
    cCoord h i * (cCoord x j * cCoord y l + cCoord x l * cCoord y j) +
    cCoord h j * (cCoord x i * cCoord y l + cCoord x l * cCoord y i) +
    cCoord h l * (cCoord x i * cCoord y j + cCoord x j * cCoord y i) := by
  simp only [d3, term_triple t he, coord_add, coord_zero]
  ring

lemma d3_term_add (t : CTrip n p) (h x y z : CPoint n p) :
    d3 (term t) h (x+y) z = d3 (term t) h x z + d3 (term t) h y z := by
  obtain ⟨i,j,l,-,-,-,he⟩ := Finset.card_eq_three.mp
    (Finset.mem_powersetCard.mp t.property).2
  simp only [d3_term t he, coord_add]
  ring

def bit (X : CInput n p) (h x y : CPoint n p) : k :=
  ∑ t, X t * d3 (term t) h x y

lemma bit_spec (b : CPoint n p → k) (hb : Public b) (X : CInput n p)
    (h x y : CPoint n p) : d3 (cubicPhase b X) h x y = bit X h x y := by
  calc
    _ = d3 b h x y + bit X h x y := by
      simp only [d3, cubicPhase, bit, term, mul_add, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    _ = _ := by rw [hb, zero_add]

lemma bit_add (X : CInput n p) (h x y z : CPoint n p) :
    bit X h (x+y) z = bit X h x z + bit X h y z := by
  simp only [bit, d3_term_add, mul_add, Finset.sum_add_distrib]

lemma bit_symm (X : CInput n p) (h x y : CPoint n p) :
    bit X h x y = bit X h y x := by
  apply Finset.sum_congr rfl
  intro t _
  unfold d3
  rw [add_comm x y]
  ring

lemma bit_self (X : CInput n p) (h x : CPoint n p) : bit X h x x = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  have ht : d3 (term t) h x x = 0 := by
    unfold d3
    rw [(productChar n p).two x, zero_add]
    simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    have hz : ∀ x : k, x+x=0 := by decide
    generalize term t h = a
    generalize term t 0 = b
    generalize term t (x+h) = c
    generalize term t x = d
    exact (show ∀ a b c d : k, a+b+(c+d)+(c+d)+(a+b)=0 by decide) a b c d
  rw [ht, mul_zero]

lemma bit_kill (X : CInput n p) (h y : CPoint n p) : bit X h h y = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  have ht : d3 (term t) h h y = 0 := by
    unfold d3
    rw [add_comm h y, add_assoc, (productChar n p).two h, add_zero]
    simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    generalize term t h = a
    generalize term t 0 = b
    generalize term t (y+h) = c
    generalize term t y = d
    exact (show ∀ a b c d : k, d+c+(b+a)+(c+d)+(a+b)=0 by decide) a b c d
  rw [ht, mul_zero]

lemma bit_smul (X : CInput n p) (h : CPoint n p) (c : k) (x y : CPoint n p) :
    bit X h (c • x) y = c • bit X h x y := by
  rcases (show ∀ c : k, c=0 ∨ c=1 by decide) c with rfl | rfl
  · simp [bit, d3]
  · simp

def polar (X : CInput n p) (h : CPoint n p) : AltForm (CPoint n p) :=
  ⟨LinearMap.mk₂ k (bit X h) (bit_add X h) (bit_smul X h)
    (fun x y z => by rw [bit_symm, bit_add, bit_symm X h y, bit_symm X h z])
    (fun c x y => by rw [bit_symm, bit_smul, bit_symm X h y]),
    bit_self X h⟩

lemma polar_apply (X : CInput n p) (h x y : CPoint n p) :
    (polar X h).form x y = bit X h x y := rfl

lemma polar_ker (X : CInput n p) (h : CPoint n p) :
    (polar X h).form h = 0 := LinearMap.ext (fun y => bit_kill X h y)

lemma off_bound (b : CPoint n p → k) (hb : Public b) (X : CInput n p)
    (h : CPoint n p) :
    (offDeriv (cubicPhase b X) h)^2 ≤ ((polar X h).nullSize : ℝ) := by
  unfold offDeriv
  split
  · simp
  · apply SpectralGauss.deriv_sq
    intro x y
    have e := bit_spec b hb X h x y
    simpa only [polar_apply, d3, zero_add, sub_eq_add_neg, ZMod.neg_eq_self_mod_two] using e

end
end GP.Nonlinear.SpectralCubic

