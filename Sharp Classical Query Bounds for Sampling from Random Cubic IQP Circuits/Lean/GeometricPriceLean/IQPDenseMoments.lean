import GeometricPriceLean.IQPForcedSparse

/-!
# Witness pairs in a vertex link

The link count Y is the number of incident triples whose two remaining
bits are both one. Its centered square controls the degree lost at vertices
with Y small. In particular the mean of (d−4Y)² / d is bounded by 32v.
-/
noncomputable section
namespace GP.Forced
open GP.Cubic GP.Paths GP.FiberRows Finset
open scoped Classical BigOperators
variable {m : ℕ} (H : Finset (Triple m)) (i : Fin m)

def link := H.filter (fun e => i ∈ e.val)

def pair (e : Triple m) := e.val.erase i

def deg : ℝ := (link H i).card

def Y (x : Site m) := ∑ e ∈ link H i, lit (pair i e) x

def cost (x : Site m) := (deg H i - 4 * Y H i x)^2 / deg H i

theorem pair_card {e : Triple m} (he : e ∈ link H i) : (pair i e).card = 2 := by
  rw [pair, card_erase_of_mem (mem_filter.mp he).2, e.property]

theorem Y_nonneg (x : Site m) : 0 ≤ Y H i x :=
  sum_nonneg fun _ _ => lit_nonneg _ _

theorem cost_nonneg (x : Site m) : 0 ≤ cost H i x :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem d_le (x : Site m) : deg H i ≤ cost H i x + 8 * Y H i x := by
  have hd : 0 ≤ deg H i := Nat.cast_nonneg _
  rcases hd.eq_or_lt with h|h
  · exact h.symm.le.trans (add_nonneg (cost_nonneg H i x) (mul_nonneg (by norm_num) (Y_nonneg H i x)))
  · rw [← sub_le_iff_le_add, cost, le_div_iff₀ h]
    linarith only [sq_nonneg (Y H i x)]

theorem Y_mean : (𝔼 x, Y H i x) = deg H i / 4 := by
  rw [show (𝔼 x, Y H i x) = ∑ e ∈ link H i, (𝔼 x, lit (pair i e) x) from
    expect_sum_comm _ _ _, sum_congr rfl (g:=fun _ => (1:ℝ)/4)
      (fun e he => by rw [lit_mean,pair_card H i he]; norm_num), sum_const,nsmul_eq_mul,deg]
  ring

theorem pair_through (j : Fin m) :
    ((link H i).filter (fun f => j ∈ pair i f)).card ≤ (verts H).card := by
  rw [← Nat.choose_one_right (verts H).card, ← card_powersetCard]
  apply card_le_card_of_injOn (fun f => (pair i f).erase j)
  · intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    apply mem_powersetCard.mpr
    refine ⟨fun l hl => mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,?_⟩,?_⟩
    · exact (mem_erase.mp (mem_erase.mp hl).2).2
    · rw [card_erase_of_mem hj, pair_card H i he]
  · intro e he f hf h
    obtain ⟨he,hj⟩ := mem_filter.mp he
    obtain ⟨hf,hk⟩ := mem_filter.mp hf
    have hp := congrArg (insert j) h
    rw [insert_erase hj, insert_erase hk, pair, pair] at hp
    have eq := congrArg (insert i) hp
    rw [insert_erase (mem_filter.mp he).2, insert_erase (mem_filter.mp hf).2] at eq
    exact Subtype.ext eq

theorem pair_neighborhood (e : Triple m) (he : e ∈ link H i) :
    ((link H i).filter (fun f => ¬ Disjoint (pair i e) (pair i f))).card ≤ 2*(verts H).card := by
  let W (j : Fin m) := (link H i).filter (fun f => j ∈ pair i f)
  refine le_trans (b:=((pair i e).biUnion W).card) (card_le_card ?_) ?_
  · intro f hf
    obtain ⟨hf,hd⟩ := mem_filter.mp hf
    obtain ⟨j,hj,hk⟩ := not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hf,hk⟩⟩
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _
      (fun j _ => pair_through H i j)).trans_eq ?_)
    rw [pair_card H i he,smul_eq_mul]

theorem pair_second (e : Triple m) (he : e ∈ link H i) :
    (∑ f ∈ link H i, 1/(2:ℝ)^((pair i e) ∪ (pair i f)).card) ≤
      deg H i /16 + 2*(verts H).card := by
  refine le_trans (b:=∑ f ∈ link H i, (1/16 + if ¬Disjoint (pair i e) (pair i f)
    then (1:ℝ) else 0)) (sum_le_sum ?_) ?_
  · intro f hf
    by_cases hd : Disjoint (pair i e) (pair i f)
    · rw [if_neg (not_not.mpr hd),card_union_of_disjoint hd,pair_card H i he,pair_card H i hf]
      norm_num
    · rw [if_pos hd]
      have h : (1:ℝ) ≤ 2^((pair i e) ∪ (pair i f)).card := one_le_pow₀ (by norm_num)
      exact (div_le_one_of_le₀ h (by positivity)).trans (by norm_num)
  · rw [sum_add_distrib, sum_const,nsmul_eq_mul,sum_boole,deg]
    refine add_le_add (by linarith) ?_
    exact_mod_cast pair_neighborhood H i e he

theorem Y_second : (𝔼 x, (Y H i x)^2) ≤ deg H i * (deg H i/16 + 2*(verts H).card) := by
  simp_rw [Y,sq,sum_mul_sum,expect_sum_comm,lit_mul,lit_mean]
  refine (sum_le_card_nsmul _ _ _ (pair_second H i)).trans_eq ?_
  rw [nsmul_eq_mul]
  rfl

theorem cost_mean : (𝔼 x, cost H i x) ≤ 32 * (verts H).card := by
  have hd : 0 ≤ deg H i := Nat.cast_nonneg _
  rcases hd.eq_or_lt with h|h
  · simp only [cost, ← h, div_zero, Fintype.expect_const]
    positivity
  have he (x) : cost H i x =
      ((deg H i)^2 - 8*deg H i*Y H i x + 16*(Y H i x)^2) / deg H i := by
    unfold cost
    ring
  simp_rw [he]
  rw [← expect_div,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,← mul_expect,
    ← mul_expect,Y_mean,div_le_iff₀ h]
  linarith only [Y_second H i]

end GP.Forced
