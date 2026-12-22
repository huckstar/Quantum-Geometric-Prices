import GeometricPriceLean.IQPForcedBase

/-!
# Small fibers for a family with many incident vertices

Choose triples greedily, each introducing at least one fresh vertex. If
b of them are active, the pattern fixes at least b bits. Distinct triples
use at least four bits jointly, even when they share two vertices.
Consequently a second-moment bound alone gives limiting mass at least
one quarter, without coloring the vertices.
-/
noncomputable section
namespace GP.Forced
open GP.Cubic GP.Paths GP.FiberRows Finset
open scoped Classical BigOperators
variable {m N b : ℕ} {H T : Finset (Triple m)}

theorem verts_mono (h : T ⊆ H) : verts T ⊆ verts H := by
  intro i hi
  obtain ⟨e,he,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨e, h he, hi⟩

theorem fresh_edges (H : Finset (Triple m)) (hc : 3*N ≤ (verts H).card) :
    ∃ T ⊆ H, T.card = N ∧ ∀ S ⊆ T, S.card ≤ (verts S).card := by
  induction N with
  | zero =>
    refine ⟨∅,empty_subset _,rfl,?_⟩
    intro S hs
    rw [subset_empty.mp hs]
    exact Nat.zero_le _
  | succ N ih =>
    obtain ⟨T,hT,ht,hrep⟩ := ih (by omega)
    have ht' : (verts T).card ≤ 3*N := (coordinate_size T).trans_eq (by rw [ht])
    obtain ⟨j,hj,hjt⟩ : ∃ j ∈ verts H, j ∉ verts T := by
      by_contra! h
      exact (not_le_of_gt (by omega : (verts T).card < (verts H).card)) (card_le_card h)
    obtain ⟨e,he,hje⟩ := mem_biUnion.mp hj
    have hne : e ∉ T := fun he' => hjt (mem_biUnion.mpr ⟨e,he',hje⟩)
    refine ⟨insert e T,insert_subset he hT, by rw [card_insert_of_not_mem hne,ht],?_⟩
    intro S hs
    by_cases hes : e ∈ S
    · have hsub : S.erase e ⊆ T := by
        exact fun f hf => (mem_insert.mp (hs (mem_erase.mp hf).2)).resolve_left
          (mem_erase.mp hf).1
      have hv : verts (S.erase e) ⊂ verts S :=
        ⟨verts_mono (erase_subset _ _),fun h => hjt (verts_mono hsub
          (h (mem_biUnion.mpr ⟨e,hes,hje⟩)))⟩
      have hi := (hrep _ hsub).trans_lt (card_lt_card hv)
      rw [card_erase_of_mem hes] at hi
      omega
    · exact hrep _ fun f hf => (mem_insert.mp (hs hf)).resolve_left (by rintro rfl; exact hes hf)

def hits (T : Finset (Triple m)) (x : Site m) : ℝ := ∑ e ∈ T, lit e.val x

theorem hits_mean (T : Finset (Triple m)) : (𝔼 x, hits T x) = (T.card:ℝ)/8 := by
  unfold hits
  rw [expect_sum_comm]
  simp_rw [lit_mean, show ∀ e : Triple m, e.val.card = 3 from fun e => e.property]
  rw [sum_const,nsmul_eq_mul]
  ring

theorem hits_sq (T : Finset (Triple m)) :
    (𝔼 x, (hits T x)^2) ≤ (T.card:ℝ)^2/16 + T.card/8 := by
  simp_rw [hits,sq,sum_mul_sum,expect_sum_comm,lit_mul,lit_mean]
  have hu (e f : Triple m) (h : f ≠ e) : 4 ≤ (e.val ∪ f.val).card := by
    by_contra! hn
    have he := eq_of_subset_of_card_le (subset_union_left (s₁:=e.val) (s₂:=f.val))
      (show (e.val ∪ f.val).card ≤ e.val.card by rw [e.property]; omega)
    have hf := eq_of_subset_of_card_le (subset_union_right (s₁:=e.val) (s₂:=f.val))
      (show (e.val ∪ f.val).card ≤ f.val.card by rw [f.property]; omega)
    exact h (Subtype.ext (hf.trans he.symm))
  refine le_trans (b:=∑ e ∈ T, ∑ f ∈ T, ((1:ℝ)/16 + if f=e then 1/8 else 0)) ?_ ?_
  · refine sum_le_sum fun e _ => sum_le_sum fun f _ => ?_
    by_cases h : f = e
    · subst f
      norm_num [e.property]
    · rw [if_neg h, add_zero]
      exact one_div_le_one_div_of_le (by norm_num)
        ((show (16:ℝ) = 2^4 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (hu e f h)))
  · simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
    rw [← sum_filter,filter_mem_eq_inter,inter_self,sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem hits_good (hrep : ∀ S ⊆ T, S.card ≤ (verts S).card)
    (x : Site m) (hb : (b:ℝ) ≤ hits T x) : good T b x = 1 := by
  let S := T.filter fun e => On e.val x
  have hn : b ≤ S.card := by
    simp only [hits,lit,sum_boole] at hb
    exact_mod_cast hb
  refine good_one (hn.trans (hrep S (filter_subset _ _))) ?_
  intro y hy j hj
  obtain ⟨e,he,hje⟩ := mem_biUnion.mp hj
  obtain ⟨he,hon⟩ := mem_filter.mp he
  rw [hon j hje]
  exact active_forces y e (by rw [hy e he]; exact on_active hon) j hje

theorem sparse_point (hrep : ∀ S ⊆ T, S.card ≤ (verts S).card) (b : ℕ) (x : Site m) :
    4*T.card*hits T x - 4*(hits T x)^2 - 4*T.card*b ≤ (T.card:ℝ)^2 * good T b x := by
  by_cases h : (b:ℝ) ≤ hits T x
  · rw [hits_good hrep x h, mul_one]
    nlinarith only [sq_nonneg ((T.card:ℝ) - 2 * hits T x),
      show 0 ≤ (T.card:ℝ)*b by positivity]
  · have hg := mul_nonneg (sq_nonneg (T.card:ℝ)) (good_nonneg T b x)
    have hu := mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg T.card (α:=ℝ))
    linarith only [hg, hu, sq_nonneg (hits T x)]

theorem sparse {ε : ℝ} (he : 0 < ε) {L : ℕ} (hl : 5 ≤ ε * L)
    (hb : 1 ≤ b) (hc : 3 * L * b ≤ (verts H).card) :
    ∃ T ⊆ H, (verts T).card ≤ 3 * L * b ∧ 1/4 - ε ≤ 𝔼 x, good T b x := by
  rw [mul_assoc] at hc
  obtain ⟨T,ht,hN,hrep⟩ := fresh_edges H hc
  refine ⟨T,ht,(coordinate_size T).trans_eq (by rw [hN,mul_assoc]),?_⟩
  have ha := expect_le_expect (s:=univ) (fun x _ => sparse_point hrep b x)
  rw [expect_sub_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect,
    Fintype.expect_const, ← mul_expect, hits_mean] at ha
  have htL : ε * T.card = ε * L * b := by rw [hN,Nat.cast_mul,mul_assoc]
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hN' : 5*(b:ℝ) ≤ ε * T.card := htL.symm ▸ mul_le_mul_of_nonneg_right hl (by positivity)
  have hn : 0 < (T.card:ℝ) := pos_of_mul_pos_right (by linarith : (0:ℝ) < ε*T.card) he.le
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  have hcost := mul_le_mul_of_nonneg_left
    (show (4:ℝ)*b+1/2 ≤ ε * T.card by linarith) hn.le
  linarith only [ha,hits_sq T,hcost]

end GP.Forced
