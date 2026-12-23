import NL.ListBound
import Mathlib.Data.Finset.Powerset

/-!
# A concrete coordinate system for cubic IQP phases

The split is into n main wires and two groups of p controls. A coefficient is
a binary label on a three-element set of wires. The read-only public phase
is an extra summand independent of the coefficients. Side information uses
a redundant array indexed by one marked control and two arbitrary wires.
-/

namespace GP.Nonlinear

abbrev CPoint (n p : ℕ) := (CDir n × CDir p) × CDir p
abbrev CSite (n p : ℕ) := Fin n ⊕ (Fin p ⊕ Fin p)
abbrev CTrip (n p : ℕ) := ↥((Finset.univ : Finset (CSite n p)).powersetCard 3)
abbrev CInput (n p : ℕ) := CTrip n p → ZMod 2
abbrev CSide (n p : ℕ) := ((Fin p ⊕ Fin p) × CSite n p × CSite n p) → ZMod 2

variable {n p : ℕ}

def cCoord (x : CPoint n p) : CSite n p → ZMod 2 :=
  Sum.elim x.1.1 (Sum.elim x.1.2 x.2)

def cubicPhase (b : CPoint n p → ZMod 2) (X : CInput n p) (x : CPoint n p) : ZMod 2 :=
  b x + ∑ t : CTrip n p, X t * ∏ i ∈ t.val, cCoord x i

/-- Lookup at an unordered triple, extended by zero on repeated indices. -/
def cEntry (X : CInput n p) (s : Finset (CSite n p)) : ZMod 2 :=
  if h : s ∈ (Finset.univ : Finset (CSite n p)).powersetCard 3 then X ⟨s,h⟩ else 0

lemma cEntry_val (X : CInput n p) (t : CTrip n p) : cEntry X t.val = X t := by
  rw [cEntry, dif_pos t.property]

def cubicSide (X : CInput n p) : CSide n p :=
  fun q => cEntry X {Sum.inr q.1, q.2.1, q.2.2}

def cubicTensor (X : CInput n p) : CDir n →ₗ[ZMod 2] CMat n where
  toFun a := Matrix.of fun j k => ∑ i, a i * cEntry X {Sum.inl i, Sum.inl j, Sum.inl k}
  map_add' a b := by
    ext j k
    simp only [Matrix.of_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, Matrix.add_apply]
  map_smul' c a := by
    ext j k
    simp only [Matrix.of_apply, Pi.smul_apply, RingHom.id_apply, Matrix.smul_apply,
      smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem card_cSite (n p : ℕ) : Fintype.card (CSite n p) = n + 2*p := by
  simp [CSite, two_mul]

theorem card_cInput (n p : ℕ) : Fintype.card (CInput n p) = 2^((n+2*p).choose 3) := by
  unfold CInput CTrip
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, card_cSite]

theorem card_cSide (n p : ℕ) : Fintype.card (CSide n p) = 2^(2*p*(n+2*p)^2) := by
  unfold CSide
  rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_prod, card_cSite,
    Fintype.card_sum, Fintype.card_fin, two_mul, sq]

theorem tensor_on_coordinate (X : CInput n p) (i j k : Fin n) :
    cubicTensor X (Pi.single i 1) j k =
      cEntry X {Sum.inl i, Sum.inl j, Sum.inl k} := by
  change (∑ a : Fin n, (Pi.single i (1 : ZMod 2) : CDir n) a *
    cEntry X {Sum.inl a, Sum.inl j, Sum.inl k}) = _
  simp [Pi.single_apply]

theorem cubic_injective {X Y : CInput n p} (hs : cubicSide X = cubicSide Y)
    (ht : cubicTensor X = cubicTensor Y) : X = Y := by
  have hcontrol (i : Fin p ⊕ Fin p) (j k : CSite n p) :
      cEntry X {Sum.inr i, j, k} = cEntry Y {Sum.inr i, j, k} :=
    congrFun hs (i,j,k)
  funext t
  rw [← cEntry_val X t, ← cEntry_val Y t]
  obtain ⟨i,j,k,-,-,-,he⟩ := Finset.card_eq_three.mp
    (Finset.mem_powersetCard.mp t.property).2
  rw [he]
  rcases i with i|i
  · rcases j with j|j
    · rcases k with k|k
      · rw [← tensor_on_coordinate X, ← tensor_on_coordinate Y, ht]
      · rw [show ({Sum.inl i,Sum.inl j,Sum.inr k} : Finset (CSite n p)) =
             {Sum.inr k, Sum.inl i, Sum.inl j} by
              ext a
              simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
        exact hcontrol _ _ _
    · rw [Finset.insert_comm]
      exact hcontrol _ _ _
  · exact hcontrol _ _ _

end GP.Nonlinear
