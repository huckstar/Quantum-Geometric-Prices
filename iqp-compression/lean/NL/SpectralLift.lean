import NL.SpectralCubic

/-! Uniformity of the restricted polar. A pivot wire supplies a cubic
monomial for each pair of non-pivot wires. An alternating form on a
subspace can be pulled back along a left inverse and lifted coefficient by
coefficient. Translation invariance then gives exact uniformity. -/
open LinearMap Module
open scoped BigOperators Classical
namespace GP.Nonlinear.SpectralCubic
noncomputable section
local notation "k" => ZMod 2
variable {n p : ℕ} {W : Type*} [AddCommGroup W] [Module k W]

def obs (h : CPoint n p) (J : W →ₗ[k] CPoint n p) (X : CInput n p) : AltForm W :=
  ⟨(polar X h).form.compl₁₂ J J, fun w => (polar X h).self (J w)⟩

lemma obs_apply (h : CPoint n p) (J : W →ₗ[k] CPoint n p) (X : CInput n p) (u v : W) :
    (obs h J X).form u v = bit X h (J u) (J v) := rfl

lemma bit_sum {α : Type*} [Fintype α] (X : α → CInput n p) (h x y : CPoint n p) :
    bit (∑ a, X a) h x y = ∑ a, bit (X a) h x y := by
  simp only [bit, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma bit_plus (X Y : CInput n p) (h x y : CPoint n p) :
    bit (X+Y) h x y = bit X h x y + bit Y h x y := by
  simp only [bit, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private def half (A : AltForm W) (g : CSite n p → W) (J : W →ₗ[k] CPoint n p)
    (u v : W) (j l : CSite n p) : k :=
  if Fintype.equivFin _ j < Fintype.equivFin _ l
  then cCoord (J u) j * (cCoord (J v) l * A.form (g j) (g l)) else 0

private lemma half_pair (A : AltForm W) (g : CSite n p → W) (J : W →ₗ[k] CPoint n p)
    (u v : W) (j l : CSite n p) :
    cCoord (J u) j * (cCoord (J v) l * A.form (g j) (g l)) =
      half A g J u v j l + half A g J v u l j := by
  let e := Fintype.equivFin (CSite n p)
  rcases lt_trichotomy (e j) (e l) with hj | hj | hj
  · simp only [half, ← show e = Fintype.equivFin _ from rfl, hj, not_lt.mpr hj.le,
      if_true, if_false, add_zero]
  · obtain rfl := e.injective hj
    simp [half, A.self]
  · simp only [half, ← show e = Fintype.equivFin _ from rfl, hj, not_lt.mpr hj.le,
      if_true, if_false, zero_add, A.skew (g j) (g l), ZMod.neg_eq_self_mod_two]
    ring

private lemma half_sum (A : AltForm W) (J : W →ₗ[k] CPoint n p)
    (L : CPoint n p →ₗ[k] W) (hL : ∀ w, L (J w) = w) (u v : W) :
    let g := fun i => L (basisPoint i)
    A.form u v = ∑ j, ∑ l, (half A g J u v j l + half A g J v u j l) := by
  let g := fun i => L (basisPoint i)
  have dec (w : W) : ∑ j, cCoord (J w) j • g j = w := by
    simp only [g, ← map_smul, ← map_sum, coords_sum, hL]
  calc
    _ = A.form (∑ j, cCoord (J u) j • g j) (∑ l, cCoord (J v) l • g l) := by rw [dec,dec]
    _ = ∑ j, ∑ l, cCoord (J u) j * (cCoord (J v) l * A.form (g j) (g l)) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => mul_left_comm _ _ _))
    _ = _ := by
      simp only [half_pair A g J, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]

private lemma half_lift (A : AltForm W) (g : CSite n p → W) (J : W →ₗ[k] CPoint n p)
    (h : CPoint n p) (i : CSite n p) (hi : cCoord h i = 1)
    (hz : ∀ w, cCoord (J w) i = 0) (j l : CSite n p) :
    ∃ X : CInput n p, ∀ u v : W, bit X h (J u) (J v) =
      half A g J u v j l + half A g J v u j l := by
  by_cases hj : Fintype.equivFin _ j < Fintype.equivFin _ l
  · by_cases hij : i = j
    · subst j
      exact ⟨0, fun u v => by simp [bit, half, hz]⟩
    by_cases hil : i = l
    · subst l
      exact ⟨0, fun u v => by simp [bit, half, hz]⟩
    have hjl : j ≠ l := by rintro rfl; exact lt_irrefl _ hj
    let t : CTrip n p := ⟨{i,j,l}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩⟩⟩
    refine ⟨fun s => if s=t then A.form (g j) (g l) else 0, ?_⟩
    intro u v
    simp only [bit, ite_mul, zero_mul, Fintype.sum_ite_eq', half, hj, if_true]
    rw [d3_term t (i:=i) (j:=j) (l:=l) rfl, hi, hz, hz]
    ring
  · exact ⟨0, fun u v => by simp [bit, half, hj]⟩

theorem obs_surj (h : CPoint n p) (J : W →ₗ[k] CPoint n p)
    (L : CPoint n p →ₗ[k] W) (hL : ∀ w, L (J w) = w)
    (i : CSite n p) (hi : cCoord h i = 1) (hz : ∀ w, cCoord (J w) i = 0) :
    Function.Surjective (obs h J) := by
  intro A
  let g := fun i => L (basisPoint i)
  choose w hw using half_lift A g J h i hi hz
  refine ⟨∑ j, ∑ l, w j l, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change bit _ h (J u) (J v) = A.form u v
  simp only [bit_sum, hw]
  exact (half_sum A J L hL u v).symm


lemma avg_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uavg (fun a => uavg (fun b => f a b)) = uavg (fun b => uavg (fun a => f a b)) := by
  simp only [uavg, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

private lemma avg_trans {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℝ) :
    uavg (fun a => f (e a)) = uavg f := by
  simp only [uavg, Equiv.sum_comp e]

theorem obs_uniform [Finite W] (h : CPoint n p) (J : W →ₗ[k] CPoint n p)
    (L : CPoint n p →ₗ[k] W) (hL : ∀ w, L (J w) = w)
    (i : CSite n p) (hi : cCoord h i = 1) (hz : ∀ w, cCoord (J w) i = 0)
    (f : AltForm W → ℝ) : uavg (fun X => f (obs h J X)) = uavg f := by
  choose t ht using obs_surj h J L hL i hi hz
  have inj (X : CInput n p) : Function.Injective (fun A => obs h J (t A + X)) := by
    intro A B e
    rw [← ht A, ← ht B]
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    have eq := congrArg (fun C : AltForm W => C.form u v) e
    simp only [obs_apply, bit_plus, add_left_inj] at eq
    exact eq
  calc
    _ = uavg (fun A => uavg (fun X => f (obs h J (t A + X)))) := by
      conv => lhs; rw [← uavg_const (α:=AltForm W) (uavg _)]
      apply uavg_congr
      intro A
      exact (avg_trans (Equiv.addLeft (t A)) (fun X => f (obs h J X))).symm
    _ = uavg (fun X => uavg (fun A => f (obs h J (t A + X)))) := avg_swap _
    _ = uavg f := by
      conv => rhs; rw [← uavg_const (α:=CInput n p) (uavg f)]
      apply uavg_congr
      intro X
      exact avg_trans (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj X))) f

end
end GP.Nonlinear.SpectralCubic
