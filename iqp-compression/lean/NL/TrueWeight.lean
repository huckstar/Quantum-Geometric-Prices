import NL.SpectralBounds

/-! Endpoint decomposition, exact cutoffs and control-variable cancellation. -/
open LinearMap Module
open scoped BigOperators Classical
namespace GP.Nonlinear.SpectralCubic
noncomputable section
local notation "k" => ZMod 2
variable {n p : ℕ}

def endpoint (b : CPoint n p → k) (X : CInput n p) (h : CPoint n p) (x : CDir n)
    (w : Controls p) :=
  cubicPhase b X ((x+h.1.1,w.1),w.2) - cubicPhase b X ((x,w.1+h.1.2),w.2+h.2)

def base (h : CPoint n p) (x : CDir n) : CPoint n p := ((x,h.1.2),h.2)

lemma endpoints (h : CPoint n p) (x : CDir n) (w : Controls p) :
    base h x + controlIn n p w + h = ((x+h.1.1,w.1),w.2) ∧
    base h x + controlIn n p w = ((x,w.1+h.1.2),w.2+h.2) := by
  have hh := (binChar p).two
  have e (a b : CDir p) : a+b+a=b := by rw [add_comm a b, add_assoc, hh, add_zero]
  simp [base, controlIn, Prod.mk_add_mk, e, add_comm h.1.2, add_comm h.2,
    add_assoc, hh]
  exact Prod.ext (Prod.ext rfl (by change w.1 + h.1.2 + h.1.2 = w.1; rw [add_assoc, hh, add_zero]))
    (by change w.2 + h.2 + h.2 = w.2; rw [add_assoc, hh, add_zero])

lemma endpoint_eq (b : CPoint n p → k) (X : CInput n p) (h : CPoint n p)
    (x : CDir n) (w : Controls p) :
    endpoint b X h x w =
      cubicPhase b X (base h x + controlIn n p w + h) -
      cubicPhase b X (base h x + controlIn n p w) := by
  rw [(endpoints h x w).1, (endpoints h x w).2]
  rfl

lemma derivative_polar (b : CPoint n p → k) (hb : Public b) (X : CInput n p)
    (h : CPoint n p) (c u v : CPoint n p) :
    let q := fun z => cubicPhase b X (z+h) - cubicPhase b X z
    q (c+(u+v)) - q (c+u) - q (c+v) + q c = bit X h u v := by
  let q := fun z => cubicPhase b X (z+h) - cubicPhase b X z
  have hq (a b' : CPoint n p) :
      q (a+b') - q a - q b' + q 0 = bit X h a b' := by
    simpa only [q, d3, zero_add] using bit_spec b hb X h a b'
  calc
    _ = (q (c+u+v) - q (c+u) - q v + q 0) - (q (c+v) - q c - q v + q 0) := by
      change q _ - q _ - q _ + q _ = _
      rw [add_assoc c u v]
      ring
    _ = _ := by rw [hq, hq, bit_add, add_sub_cancel_left]

lemma endpoint_polar (b : CPoint n p → k) (hb : Public b) (X : CInput n p)
    (h : CPoint n p) (x : CDir n) (u v : Controls p) :
    let q := endpoint b X h x
    q (u+v) - q u - q v + q 0 = (obs h (controlIn n p) X).form u v := by
  simp only [endpoint_eq, map_add, map_zero, add_zero, obs_apply]
  exact derivative_polar b hb X h _ _ _

theorem obs_of_affine (b : CPoint n p → k) (hb : Public b)
    (X Y : CInput n p) (h : CPoint n p) (c : k) (L : Controls p →ₗ[k] k)
    (he : ∀ w, endpoint b X h 0 w = endpoint b Y h 0 w + c + L w) :
    obs h (controlIn n p) X = obs h (controlIn n p) Y := by
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change (obs h (controlIn n p) X).form u v = (obs h (controlIn n p) Y).form u v
  have hx := endpoint_polar b hb X h 0 u v
  have hy := endpoint_polar b hb Y h 0 u v
  simp only [he, map_add, map_zero] at hx
  rw [← hx, ← hy]
  ring

theorem bad_iff (b : CPoint n p → k) (hb : Public b) (X Y : CInput n p)
    (h : CPoint n p) (c : k) (he : ∀ w, endpoint b X h 0 w = endpoint b Y h 0 w + c) :
    h ∈ bad X ↔ h ∈ bad Y := by
  have e := obs_of_affine b hb X Y h c 0 (by simpa using he)
  simp only [bad, Finset.mem_filter, e]

lemma null_le {V : Type*} [AddCommGroup V] [Module k V] [Finite V]
    (A : AltForm V) (ha : A.nullSize < 2^11) : A.nullSize ≤ 2^10 := by
  letI : Module.Finite k V := Module.Finite.of_finite
  simp only [AltForm.nullSize, Module.natCard_eq_pow_finrank (K:=k) (V:=ker A.form),
    Nat.card_eq_fintype_card (α:=k), ZMod.card] at ha ⊢
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_lt_succ
  by_contra hc
  exact (not_le_of_lt ha) (Nat.pow_le_pow_right (by decide) (le_of_not_gt hc))

lemma card_controls (p : ℕ) : Fintype.card (Controls p) = (2^p)^2 := by
  simp [Controls, CDir, ZMod.card, sq]

theorem weight_bound (b : CPoint n p → k) (hb : Public b) (X : CInput n p)
    (h : CPoint n p) (hh : h ∉ bad X) (x : CDir n) :
    |(∑ w : Controls p, walSign (endpoint b X h x w)) / (2:ℝ)^p| ≤ 2^5 := by
  have hc := null_le _ (good_of_not_bad hh).2
  have hd : (Nat.card (ker (obs h (controlIn n p) X).form) : ℝ) ≤ 2^10 := by
    unfold AltForm.nullSize at hc
    exact_mod_cast hc
  have hq := SpectralGauss.gauss_sq (endpoint b X h x) _
    (endpoint_polar b hb X h x)
  rw [card_controls, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hq
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, div_pow, div_le_iff₀ (by positivity)]
  apply hq.trans
  rw [mul_comm (_ ^ 2), show ((2:ℝ)^5)^2 = (2:ℝ)^10 by norm_num]
  exact mul_le_mul_of_nonneg_right hd (by positivity)


lemma raw_endpoint (b : CPoint n p → k) (X : CInput n p) (h : CPoint n p) :
    rawDeriv (cubicPhase b X) h =
    ∑ x : CDir n, ∑ w : Controls p, walSign (endpoint b X h x w) := by
  let e : (CDir n × Controls p) ≃ CPoint n p :=
    (Equiv.prodAssoc (CDir n) (CDir p) (CDir p)).symm.trans
      (Equiv.addRight ((0,h.1.2),h.2))
  let g (t : CDir n × Controls p) := walSign (endpoint b X h t.1 t.2)
  rw [← Fintype.sum_prod_type g]
  symm
  apply Fintype.sum_equiv e
  rintro ⟨x,w⟩
  have he : e (x,w) = base h x + controlIn n p w := by
    rw [(endpoints h x w).2]
    exact Prod.ext (Prod.ext (add_zero x) rfl) rfl
  simp only [g, he, endpoint_eq, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

theorem offDeriv_endpoint (b : CPoint n p → k) (X : CInput n p) (h : CPoint n p)
    (hh : h ∉ bad X) : offDeriv (cubicPhase b X) h =
    (∑ x : CDir n, (∑ w : Controls p, walSign (endpoint b X h x w)) / (2:ℝ)^p) /
      Real.sqrt ((2:ℝ)^n) := by
  have hn : h ≠ 0 := by rintro rfl; exact (good_of_not_bad hh).1 rfl
  have hc : (Fintype.card (CPoint n p) : ℝ) = ((2:ℝ)^p)^2 * (2:ℝ)^n := by
    simp [CPoint, CDir, ZMod.card]
    ring
  rw [offDeriv, if_neg hn, derivSum, raw_endpoint, hc, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_rev]
  ring

end
end GP.Nonlinear.SpectralCubic

