import GeometricPriceLean.IQPBlockMasks
import GeometricPriceLean.IQPMasks

/-! The five moment inequalities for the actual tilted face sampler. -/
noncomputable section
namespace GP.Block
open GP.Cubic GP.Paths GP.Face GP.Mixture Finset Real
open scoped BigOperators Classical NNReal
variable {k d m : ℕ}

def weight (a : Site m → Bit) (e : (Fin k × Fin d) ↪ Fin m) (c : ℝ) (v : ℝ≥0)
    (i : Mask k d) (X : Tape m) (y : Site m) :=
  wt c v a (face (block e i) y) X

def exceptional (e : (Fin k × Fin d) ↪ Fin m) (A : ℝ) (i : Mask k d) (y z : Site m) :=
  if z ∈ face (block e i) y then A^(2^k : ℕ) else 0

theorem exceptional_avg (e : (Fin k × Fin d) ↪ Fin m) (A : ℝ) (i : Mask k d) (y : Site m) :
    (𝔼 z, exceptional e A i y z) = (2:ℝ)^k * A^(2^k : ℕ) / (2:ℝ)^m := by
  rw [Fintype.expect_eq_sum_div_card,site_card]
  unfold exceptional
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_face,card,nsmul_eq_mul]
  push_cast
  rfl

theorem singleton (a : Site m → Bit) (c : ℝ) (v : ℝ≥0) (y : Site m) (X : Tape m) :
    wt c v a {y} X = bump c v (Single.amp a X y) := by simp [wt]

theorem bounds (a : Site m → Bit) (e : (Fin k × Fin d) ↪ Fin m) (c : ℝ) (v : ℝ≥0)
    (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) (hw : (2:ℝ)^k * 2 ≤ u)
    (hv : 1/u ≤ (v:ℝ)/2) (hscale : log (scale c v) ≤ u) :
    Masks.Moments (weight a e c v) (fun X y => bump c v (Single.amp a X y))
      (exceptional e (scale c v)) (overlap (scale c v)) (sec c v) (exp (-(u^6))) := by
  have cmp (S T : Finset (Site m)) (hs : S.card ≤ 2^k) (ht : T.card ≤ 2^k) :=
    compare a c v S T u hu hm (by
      have hz : (↑(S.card+T.card : ℕ):ℝ) ≤ (2:ℝ)^k + 2^k := by
        exact_mod_cast Nat.add_le_add hs ht
      linarith only [hw,hz]) hv hscale
  have size (i : Mask k d) (y : Site m) : (face (block e i) y).card ≤ 2^k := by
    rw [card_face,card]
  have one (y : Site m) : (1:ℕ) ≤ 2^k := one_le_pow₀ (by decide)
  have sing (y : Site m) : ({y} : Finset (Site m)).card ≤ 2^k := by
    rw [card_singleton]; exact one y
  have sc (n : ℕ) : (sec c v)^n ≤ (scale c v)^n :=
    pow_le_pow_left₀ (sec_pos c v).le (scale_sec _ _) _
  refine ⟨fun _ _ _ => wt_pos _ _ _ _ _,?_,?_,?_,?_,?_⟩
  · intro i y
    have h := cmp (face (block e i) y) ∅ (size i y) (by simp)
    simp only [inter_empty,card_empty,pow_zero,show ∀ X, wt c v a ∅ X = 1 from
      fun X => by simp [wt],mul_one] at h
    unfold weight
    linarith only [(abs_le.mp h).1]
  · intro i y z
    have h := (abs_le.mp (cmp _ _ (size i y) (size i z))).2
    unfold weight exceptional
    split
    · rename_i hz
      rw [same _ _ _ hz,inter_self,card_face,card] at h
      rw [same _ _ _ hz]
      linarith only [h,sc (2^k)]
    · rename_i hz
      rw [disjoint_iff_inter_eq_empty.mp (separate _ _ _ hz),card_empty,pow_zero] at h
      linarith only [h]
  · intro i j
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro y _
    have h := (abs_le.mp (cmp _ _ (size i y) (size j y))).2
    rw [Face.inter,card_face,hit_count] at h
    unfold weight overlap
    split
    · rename_i hz
      rw [hz,pow_zero,pow_one] at h
      linarith only [h]
    · linarith only [h,sc (2^hits i j),sec_pos c v]
  · intro i
    rw [expect_comm]
    apply le_expect univ_nonempty
    intro y _
    have h := (abs_le.mp (cmp _ _ (size i y) (sing y))).1
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr (self_mem _ _)),card_singleton,pow_one] at h
    simp_rw [singleton] at h
    unfold weight
    linarith only [h]
  · rw [expect_comm]
    apply expect_le univ_nonempty
    intro y _
    have h := (abs_le.mp (cmp _ _ (sing y) (sing y))).2
    rw [inter_self,card_singleton,pow_one] at h
    simp_rw [singleton,← sq] at h
    linarith only [h]

def loss (u : ℝ) := √(1/u + 3 * exp (-(u^6))) + √(exp 1/u + 4 * exp (-(u^6)))

theorem approximation [NeZero d] (a : Site m → Bit) (e : (Fin k × Fin d) ↪ Fin m) (c : ℝ)
    (v : ℝ≥0) (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) (hw : (2:ℝ)^k * 2 ≤ u)
    (hv : 1/u ≤ (v:ℝ)/2) (hscale : log (scale c v) ≤ u)
    (hk : (k:ℝ) ≤ u) (hd : u^3 ≤ d) (hkd : k*d ≤ m) (hkp : 0 < k)
    (h : 2^k * log (scale c v) ≤ (k:ℝ)*log u) :
    Masks.distance (Masks.law (weight a e c v))
      (fun X y => bump c v (Single.amp a X y)) ≤ loss u := by
  refine (Masks.label_bound (bounds a e c v u hu hm hw hv hscale)).trans ?_
  unfold loss
  refine add_le_add (sqrt_le_sqrt (add_le_add ?_ le_rfl)) (sqrt_le_sqrt (add_le_add ?_ le_rfl))
  · refine expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun y _ => ?_
    rw [exceptional_avg]
    exact label_bound (scale_ge _ _) (by linarith) hd hkd hkp h
  · exact expect_le univ_nonempty fun i _ =>
      overlap_bound i (scale_ge _ _) (by linarith) hk hd h

end GP.Block
