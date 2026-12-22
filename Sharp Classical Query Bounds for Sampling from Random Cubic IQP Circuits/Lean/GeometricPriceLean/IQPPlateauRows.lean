import GeometricPriceLean.IQPPlateauPair
import GeometricPriceLean.IQPPlateauAnalysis
import GeometricPriceLean.IQPFaces

/-! Partial amplitudes from the complement of the quadrant where a pair is active.
A full amplitude and disjoint pairs' residuals give orthogonal rows. -/
noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Paths GP.Adaptive GP.Single Finset
open scoped BigOperators Classical
variable {m : ℕ} (a : Site m → Bit) (y : Site m) (P Q : Finset (Fin m))

def active (P : Finset (Fin m)) (x : Site m) : ℝ := if ∀ i ∈ P, x i = 1 then 1 else 0

theorem joint_active (x : Site m) :
    active P x * active Q x = active (P ∪ Q) x := by
  have he : (∀ i ∈ P ∪ Q, x i = 1) ↔ (∀ i ∈ P, x i = 1) ∧ (∀ i ∈ Q, x i = 1) := by
    simp [or_imp,forall_and]
  simp only [active,he]
  by_cases h : ∀ i ∈ P, x i = 1
  · rw [if_pos h, one_mul]
    by_cases hq : ∀ i ∈ Q, x i = 1
    · rw [if_pos hq, if_pos (And.intro h hq)]
    · rw [if_neg hq, if_neg (fun hh => hq hh.2)]
  · rw [if_neg h, zero_mul, if_neg (fun hh => h hh.1)]

theorem active_mass :
    ∑ x, active P x * vec a y x ^ 2 = 1 / (2:ℝ)^P.card := by
  have he : univ.filter (fun x : Site m => ∀ i ∈ P, x i = 1) = Face.face Pᶜ 1 := by
    ext x
    simp [Face.mem_face]
  have hc : P.card ≤ m := by simpa using card_le_univ P
  simp only [active,ite_mul,one_mul,zero_mul,vec_sq]
  rw [← sum_filter,he,sum_const,Face.card_face,card_compl,Fintype.card_fin,site_card,nsmul_eq_mul]
  push_cast
  rw [← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity),
    ← pow_add,Nat.sub_add_cancel hc,one_mul]

theorem alpha_sq : α^2 = 3/4 := Real.sq_sqrt (by norm_num)

def part (x : Site m) := (1 - active P x) * vec a y x / α
def rest (x : Site m) := (1 - 4 * active P x) * vec a y x / (2*α)

theorem combine (x : Site m) : part a y P x = α * vec a y x + rest a y P x / 2 := by
  unfold part rest
  have hp := α_pos.ne'
  field_simp
  ring_nf
  rw [show α^3 = 3/4*α by rw [pow_succ,alpha_sq]]
  ring

theorem sum_combine (X : Tape m) :
    GP.Moments.sumPhase (part a y P) X = α*amp a X y +
      GP.Moments.sumPhase (rest a y P) X/2 := by
  simp only [amp,GP.Moments.sumPhase,combine,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_div]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring)
    (sum_congr rfl fun _ _ => by ring)

theorem seen_part (X : Tape m) :
    GP.Moments.sumPhase (part a y P) (complete P X) = GP.Moments.sumPhase (part a y P) X := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ i ∈ P, x i = 1
  · rw [part,active,if_pos h]; ring
  push_neg at h
  obtain ⟨i,hi,hx⟩ := h
  have hz : x i = 0 := by
    have hs : ∀ u : Bit, u ≠ 1 → u = 0 := by decide
    exact hs _ hx
  have he : row (cube x) (complete P X) = row (cube x) X := by
    rw [row_eval,row_eval]
    apply sum_congr rfl
    intro e _
    by_cases hP : P ⊆ e.val
    · have he' : cube x e = 0 := prod_eq_zero (hP hi) hz
      rw [he',zero_mul,zero_mul]
    · simp [complete,known,hP]
  rw [he]

theorem part_sq (hP : P.card = 2) : ∑ x, part a y P x ^ 2 = 1 := by
  have hp (x : Site m) : part a y P x ^ 2 =
      (vec a y x ^ 2 - active P x * vec a y x ^ 2)/α^2 := by
    unfold part active
    split <;> simp [div_pow]
  simp_rw [hp]
  rw [← sum_div,sum_sub_distrib,vec_norm,active_mass,hP,alpha_sq]
  norm_num

theorem rest_sq (hP : P.card = 2) : ∑ x, rest a y P x ^ 2 = 1 := by
  have hp (x : Site m) : rest a y P x ^ 2 =
      (vec a y x ^ 2 + 8 * (active P x * vec a y x ^ 2))/(2*α)^2 := by
    unfold rest active
    split <;> ring
  simp_rw [hp]
  rw [← sum_div,sum_add_distrib,← mul_sum,vec_norm,active_mass,hP,mul_pow,alpha_sq]
  norm_num

theorem orth_rest (hP : P.card = 2) : Orth (vec a y) (rest a y P) := by
  have hp (x : Site m) : vec a y x * rest a y P x =
      (vec a y x ^ 2 - 4 * (active P x * vec a y x ^ 2))/(2*α) := by unfold rest; ring
  unfold Orth
  simp_rw [hp]
  rw [← sum_div,sum_sub_distrib,← mul_sum,vec_norm,active_mass,hP]
  norm_num

theorem orth_two (hP : P.card = 2) (hQ : Q.card = 2) (hd : Disjoint P Q) :
    Orth (rest a y P) (rest a y Q) := by
  have hp (x : Site m) : rest a y P x * rest a y Q x =
      (vec a y x ^ 2 - 4 * (active P x * vec a y x ^ 2) -
       4 * (active Q x * vec a y x ^ 2) + 16 * (active (P ∪ Q) x * vec a y x ^ 2))/(2*α)^2 := by
    rw [← joint_active]
    unfold rest
    ring
  unfold Orth
  simp_rw [hp]
  rw [← sum_div,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    ← mul_sum,vec_norm,active_mass,active_mass,active_mass,card_union_of_disjoint hd,hP,hQ]
  norm_num

theorem row_flat (hu : 64 ≤ Comparison.size m) {b : Site m → ℝ}
    (hb : ∀ x, |b x| ≤ 4 * |vec a y x|) :
    ∀ x, |b x| ≤ GP.Moments.flatBound m ((Comparison.size m)^10) := by
  intro x
  have he : |vec a y x| = 1 / Real.sqrt ((2:ℝ)^m) := by
    rw [← Real.sqrt_sq_eq_abs,vec_sq,site_card,Real.sqrt_div (by norm_num)]; simp
  refine (hb x).trans ?_
  rw [he,← mul_div_assoc,mul_one,GP.Moments.flatBound]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : (2:ℝ) ≤ Comparison.size m ^ 10 :=
    (show 2 ≤ Comparison.size m by linarith).trans
      (le_self_pow₀ (by linarith) (by decide))
  exact le_trans (by norm_num : (4:ℝ) ≤ 2^(2:ℝ)) (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) hh)

theorem unit_vec (hu : 64 ≤ Comparison.size m) : UnitRow (vec a y) :=
  ⟨vec_norm _ _, row_flat a y hu (fun _ => le_mul_of_one_le_left (abs_nonneg _) (by norm_num))⟩

theorem unit_part (hP : P.card = 2) (hu : 64 ≤ Comparison.size m) :
    UnitRow (part a y P) := by
  refine ⟨part_sq a y P hP,row_flat a y hu (fun x => ?_)⟩
  have hp := α_pos
  have h1 : 1 ≤ 4*α := by nlinarith [alpha_sq]
  rw [part,abs_div,abs_mul,abs_of_pos hp,div_le_iff₀ hp,mul_right_comm 4]
  exact mul_le_mul_of_nonneg_right
    (by unfold active; split <;> norm_num <;> linarith) (abs_nonneg _)

theorem unit_rest (hP : P.card = 2) (hu : 64 ≤ Comparison.size m) :
    UnitRow (rest a y P) := by
  refine ⟨rest_sq a y P hP,row_flat a y hu (fun x => ?_)⟩
  have hp := α_pos
  have h1 : 3 ≤ 8*α := by nlinarith [alpha_sq]
  rw [rest,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*α),
    div_le_iff₀ (by positivity),mul_right_comm 4]
  exact mul_le_mul_of_nonneg_right
    (by unfold active; split <;> norm_num <;> linarith) (abs_nonneg _)

theorem orth_labels (z : Site m) (hz : z ∉ Face.face P y) :
    Orth (part a y P) (part a z P) := by
  rw [Face.mem_face] at hz
  push_neg at hz
  obtain ⟨i,hi,hn⟩ := hz
  let d : Site m := Pi.single i 1
  have hd : row (y+z) d ≠ 0 := by
    rw [show d = Pi.single i 1 from rfl,row_single,Pi.add_apply]
    intro h
    have hs : y i + y i = 0 := by rw [← two_mul,show (2:Bit) = 0 by decide,zero_mul]
    exact hn (add_left_cancel (h.trans hs.symm))
  have hp (x : Site m) : active P (x+d) = active P x := by
    have ht (j : Fin m) (hj : j ∈ P) : (x+d) j = x j := by
      have hne : j ≠ i := by rintro rfl; contradiction
      simp [d,Pi.single_apply,hne]
    unfold active
    simp only [show (∀ j ∈ P, (x+d) j = 1) ↔ ∀ j ∈ P, x j = 1 from
      forall_congr' (fun j => forall_congr' (fun hj => by rw [ht j hj]))]
  have eq (x : Site m) : part a y P x * part a z P x =
      ((1-active P x) / α / Real.sqrt (Fintype.card (Site m))) ^ 2 *
        paritySign (row (y+z) x) := by
    have hy : row x y = row y x := by simp [row_eval,mul_comm]
    have hz' : row x z = row z x := by simp [row_eval,mul_comm]
    rw [part,part,vec,vec,walsh,walsh,hy,hz',row_add,LinearMap.add_apply,sign_add]
    ring_nf
    rw [sign_sq]
    ring
  unfold Orth
  have h := Equiv.sum_comp (Equiv.addRight d) (fun x => part a y P x * part a z P x)
  simp only [Equiv.coe_addRight,eq,hp,map_add,paritySign_flip _ _ hd,mul_neg,sum_neg_distrib] at h
  simp_rw [eq]
  linarith only [h]

end GP.Plateau
