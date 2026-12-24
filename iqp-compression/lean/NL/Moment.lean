import NL.Offset
import NL.BlockConditions

/-! Counting the exceptional label tuples, controlling the small subspaces,
and removing the artificial diagonal of the offset. -/
namespace GP.Nonlinear.Moment
open Finset Module LinearMap
open scoped Classical
noncomputable section
variable {n p s d : ℕ}

def low (p s : ℕ) := univ.filter fun u : Fin s → CDir p =>
  100 * finrank (ZMod 2) (range (combineLabels u)) < 99 * s

theorem low_count (p s : ℕ) : (low p s).card ≤ 2^(p*(99*s/100)+(99*s/100)*s) := by
  let r := 99*s/100
  let T := (Fin r → CDir p) × (Fin s → CDir r)
  let dec (f : T) (j : Fin s) : CDir p := ∑ i, f.2 j i • f.1 i
  have h : (low p s).card ≤ (univ : Finset T).card := by
    apply card_le_card_of_surjOn dec
    intro u hu
    have ht := (mem_filter.mp hu).2
    rw [combineLabels, Fintype.range_linearCombination] at ht
    obtain ⟨v, -, hv⟩ := Slices.generators (Set.range u)
      (show finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range u)) ≤ r by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
        rw [mul_comm]; exact ht.le)
    have hc : ∀ j : Fin s, ∃ c : CDir r, ∑ i, c i • v i = u j := by
      intro j
      apply (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp
      rw [hv]
      exact Submodule.subset_span (Set.mem_range_self j)
    choose c hc using hc
    exact ⟨(v,c),mem_univ _,funext hc⟩
  simpa [T,CDir,r,ZMod.card,pow_mul,pow_add] using h

theorem rows_trivial (M : Core n p) (P : PairQ n) (W : Weight n p)
    (hw : ∀ u x, |W u x| ≤ (2:ℝ)^5) (u : Fin s → CDir p)
    (V : Submodule (ZMod 2) (Slot s → ZMod 2)) :
    |∑ X : Fin n → V, rowIntegrand M P W u (fun i => (X i).val)| ≤
      (2:ℝ)^(n * finrank (ZMod 2) V + 10*s) := by
  have h (X : Rows n s) : |rowIntegrand M P W u X| ≤ (2:ℝ)^(10*s) := by
    have ha (x : ZMod 2) : |walSign x| = 1 := by unfold walSign; split <;> simp
    rw [rowIntegrand, abs_mul, ha, mul_one, rowWeight, Finset.abs_prod]
    refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hw _ _)).trans ?_
    simp only [prod_const, card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, ← pow_mul]
    exact le_of_eq (congrArg (fun j : ℕ => (2:ℝ)^j) (by ring))
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun _ _ => h _).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
      Module.card_fintype (Module.finBasis (ZMod 2) V), Fintype.card_fin, Fintype.card_fin,
      ZMod.card, pow_add, mul_comm n, pow_mul]
  push_cast
  rw [pow_mul]

theorem no_diagonal (f : Offset n → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a, f (offDiag a)) ≤ (2:ℝ)^n * ∑ a, f a := by
  let L (b : CDir n) : Offset n := fun ij => if ij.1 = ij.2 then b ij.1 else 0
  have hh (a : Offset n) : f (offDiag a) ≤ ∑ b, f (a + L b) := by
    let t : CDir n := fun i => a (i,i)
    have ht : offDiag a = a + L t := by
      funext ⟨i,j⟩
      by_cases h : i = j
      · subst j
        simp [offDiag,L,t,show ∀ z : ZMod 2, z+z=0 by decide]
      · simp [offDiag,L,h]
    rw [ht]
    exact single_le_sum (f := fun b => f (a + L b)) (fun _ _ => hf _) (mem_univ t)
  apply (sum_le_sum (fun a _ => hh a)).trans
  rw [sum_comm]
  have hs (b : CDir n) : ∑ a, f (a + L b) = ∑ a, f a :=
    Fintype.sum_equiv (Equiv.addRight (L b)) _ _ (fun _ => rfl)
  simp [hs,CDir,ZMod.card]


/-- The three inequalities account respectively for the codimension of small
spaces, exceptional label tuples, and the contribution of the remaining rows. -/
structure Budget (n p s d : ℕ) : Prop where
  ev : Even s
  big : 4000*p ≤ n
  pos : 1 ≤ p
  labels : n+10*s^2+10*s+p*(99*s/100)+(99*s/100)*s+d+8*s+1 ≤ p*s
  rows : n+10*s^2+d+8*s+1 ≤ 28*p*s

theorem one_offset {M : Core n p} {P : PairQ n} {W : Weight n p}
    (hb : Budget n p s d)
    (hw : ∀ u x, |W u x| ≤ (2:ℝ)^5)
    (hc : ∀ (u : Fin s → CDir p) (V : Submodule (ZMod 2) (Slot s → ZMod 2)),
      99*s ≤ 100 * finrank (ZMod 2) (range (combineLabels u)) →
      Isotropic V → 99*s ≤ 100 * finrank (ZMod 2) V →
      |∑ X : Fin n → V, rowIntegrand M P W u (fun i => (X i).val)| * 2^(28*p*s)
        ≤ (2:ℝ)^(n*s)) :
    (∑ A : Offset n, |probeK M P W (offDiag A)|^s) * 2^(d+8*s) ≤ Fintype.card (Offset n) := by
  let T (u : Fin s → CDir p) := ∑ X : Rows n s,
    if RowsOrthogonal X then rowIntegrand M P W u X else 0
  let B : ℝ := (2:ℝ)^(10*s^2) * 2^(n*s+10*s)
  let C : ℝ := (2:ℝ)^(10*s^2) * ((2:ℝ)^(n*s) / 2^(28*p*s))
  have hall (u : Fin s → CDir p) : |T u| ≤ B := by
    apply isotropic_expansion_bound _ _ (by positivity)
    intro V hV
    apply (rows_trivial M P W hw u V).trans
    exact pow_le_pow_right₀ (by norm_num)
      (Nat.add_le_add_right (Nat.mul_le_mul_left n hV.dim_le) _)
  have hreg (u : Fin s → CDir p) (hu : u ∉ low p s) : |T u| ≤ C := by
    apply isotropic_expansion_bound _ _ (by positivity)
    intro V hV
    apply (le_div_iff₀ (by positivity)).mpr
    by_cases hv : 99*s ≤ 100 * finrank (ZMod 2) V
    · exact hc u V (le_of_not_gt (fun ht => hu (mem_filter.mpr ⟨mem_univ _,ht⟩))) hV hv
    apply (mul_le_mul_of_nonneg_right (rows_trivial M P W hw u V) (by positivity)).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have hd := Nat.mul_le_mul_left n (le_of_not_ge hv)
    nlinarith only [hd, Nat.mul_le_mul_right s hb.big, Nat.mul_le_mul_right s hb.pos]
  have hsum : ∑ u, T u ≤ (2:ℝ)^(p*(99*s/100)+(99*s/100)*s) * B + (2:ℝ)^(p*s) * C := by
    calc
      _ ≤ ∑ u, ((if u ∈ low p s then B else 0) + C) := by
        apply sum_le_sum
        intro u _
        apply (le_abs_self _).trans
        split
        · exact (hall u).trans (le_add_of_nonneg_right (by unfold C; positivity))
        · rename_i hu; rw [zero_add]; exact hreg u hu
      _ = ((low p s).card:ℝ)*B + (2:ℝ)^(p*s)*C := by
        rw [sum_add_distrib, ← sum_filter]
        simp [CDir,ZMod.card,pow_mul]
      _ ≤ _ := by
        gcongr
        exact_mod_cast low_count p s
  have hnum : (∑ u, T u) * 2^(n+d+8*s) ≤ (2:ℝ)^(n*s) * 2^(p*s) := by
    apply (mul_le_mul_of_nonneg_right hsum (by positivity)).trans
    rw [add_mul]
    let D := (2:ℝ)^(n*s) * 2^(p*s)
    have h1 : (2:ℝ)^(p*(99*s/100)+(99*s/100)*s) * B * 2^(n+d+8*s) * 2 ≤ D := by
      unfold B D
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have := hb.labels
      omega
    have h2 : (2:ℝ)^(p*s) * C * 2^(n+d+8*s) * 2 ≤ D := by
      unfold C D
      rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      simp only [← pow_add, ← pow_succ]
      apply pow_le_pow_right₀ (by norm_num)
      have := hb.rows
      omega
    change _ ≤ D
    linarith only [h1,h2]
  have hav : uavg (fun A : Offset n => (probeK M P W A)^s) * 2^(n+d+8*s) ≤ 1 := by
    rw [offset_expansion,div_mul_eq_mul_div,div_le_iff₀ (by positivity), one_mul]
    exact hnum
  have hh := no_diagonal (fun A => |probeK M P W A|^s) (fun _ => by positivity)
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  simp only [hb.ev.pow_abs]
  unfold uavg at hav
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul] at hav
  rw [add_assoc,pow_add] at hav
  convert hav using 1
  ring

end
end GP.Nonlinear.Moment

