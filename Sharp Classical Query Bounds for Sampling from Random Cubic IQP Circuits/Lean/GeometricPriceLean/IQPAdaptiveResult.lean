import GeometricPriceLean.IQPListLower
import GeometricPriceLean.IQPGreedy
import GeometricPriceLean.IQPMatching
import GeometricPriceLean.IQPMatchingRate
import GeometricPriceLean.IQPCosTest
import GeometricPriceLean.IQPCosShift

/-! An adaptive coordinate-query lower bound from small unread matchings.
Every realized transcript can select its own matching. The list test holds
simultaneously over all these choices, before any random seed is drawn. -/
noncomputable section
namespace GP.Raw
open GP.Cubic GP.Paths GP.Adaptive GP.FiberRows GP.ListRate GP.ListTest Filter Module Finset
open scoped Classical BigOperators

abbrev Matching (m : ℕ) := {T : Finset (Triple m) // T.card = k m ∧
  (T : Set (Triple m)).PairwiseDisjoint (fun e => e.val)}

def budget (m : ℕ) := k m * (3 * (m-1).choose 2)

variable {m : ℕ}

def V (T : Matching m) := coordinate T.val

theorem count_matchings : (Fintype.card (Matching m) : ℝ) ≤ (m:ℝ)^(3*k m) := by
  let e : Matching m → {T : Finset (Triple m) // T.card = k m} :=
    fun t => ⟨t.val,t.property.1⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (Subtype.mk.inj he)
  have h := Fintype.card_le_of_injective e hi
  rw [Fintype.card_finset_len,triple_card] at h
  have hn : Fintype.card (Matching m) ≤ m^(3*k m) :=
    h.trans ((Nat.choose_le_pow _ _).trans (by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.choose_le_pow m 3) _))
  exact_mod_cast hn

theorem budget_bound : ∀ᶠ m : ℕ in atTop,
    (budget m : ℝ) ≤ 19*(m:ℝ)^2*h m := by
  filter_upwards [matching_rates] with m hm
  refine le_trans ?_ hm.2.2.2.2.2
  norm_cast
  unfold budget
  have hb := (Nat.choose_le_pow (m-1) 2).trans (Nat.pow_le_pow_left (Nat.sub_le m 1) 2)
  exact (Nat.mul_le_mul_left (k m) (Nat.mul_le_mul_left 3 hb)).trans (by ring_nf; exact le_rfl)

/-- Unconditional over finite randomized coordinate-query trees. The error
is averaged over the uniform input tape after mixing the seeds. -/
theorem adaptive_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (Ω : Type) [Fintype Ω]
    (μ : Ω → ℝ), (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Greedy.Coordinates (t r)) →
    (∀ r X, finrank Bit ((t r).space X) + budget m ≤ m.choose 3) →
    13/100 - ε ≤ 𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X) := by
  filter_upwards [eventually_ge_atTop 3, matching_rates, ListTest.adaptive 400 he
    zero_lt_one CosTest.range CosTest.lipschitz] with m hm hms ho
  obtain ⟨_,hb,hs,hD,hcount,_⟩ := hms
  have allmass (T : Matching m) (i : Option (Index (V T))) : p (V T) i ≤ B m := by
    have hx := matching_bound T.val T.property.2 i
    rw [T.property.1] at hx
    exact hx.trans hb
  have ha : admissible 400 (V (m:=m)) := by
    refine ⟨count_matchings.trans hcount, fun T => ⟨⟨T.val.biUnion Subtype.val,
      coordinate_support _, ?_⟩, fun i => allmass T (some i)⟩⟩
    have hz := coordinate_size T.val
    rw [T.property.1] at hz
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hz).trans hD
  let R := (1 + 3 * Real.exp (-2))/2 - 13/100
  have hR : 0 ≤ R := by unfold R; linarith [Real.exp_pos (-2)]
  have hshift (i : Matching m) (c : ℝ) : Pisier.K (1 - p (V i) none) CosTest.g c ≤ R :=
    CosShift.gap _ _ (by linarith [allmass i none])
  intro a Ω _ μ hp hn t ht hr
  have hc : ∀ r, Lower.Covers (shifts V) (t r) := by
    intro r X
    obtain ⟨T,hk,hpair,hsub⟩ := Greedy.select (k m) (t r) (ht r) hm (hr r) X
    let i : Matching m := ⟨T,hk,hpair⟩
    exact ⟨i,fun d hd => hsub ((mem_shifts V i d).mp hd)⟩
  have hx := ho a _ V ha R hR hshift Ω μ hp hn t hc
  rw [CosTest.ideal] at hx
  unfold R at hx
  linarith only [hx]


/-- At one percent mean TV, some *positive probability* run reads more
than the indicated number of distinct coordinates. Repeated queries
count just once. This is a worst-case conclusion. -/
theorem one_percent :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (Ω : Type) [Fintype Ω]
    (μ : Ω → ℝ), (∀ r, 0 ≤ μ r) → (∑ r, μ r = 1) →
    ∀ t : Ω → Strategy Bit (Tape m) (Site m), (∀ r, Greedy.Coordinates (t r)) →
    (𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X)) ≤ 1/100 →
    ∃ r X, 0 < μ r ∧ m.choose 3 < (Greedy.seen (t r) X).card + budget m := by
  filter_upwards [adaptive_lower (show (0:ℝ) < 1/100 by norm_num)] with m hl
  intro a Ω _ μ hp hn t ht he
  by_contra! hall
  obtain ⟨s,hs⟩ : ∃ s, 0 < μ s := by
    by_contra! hnpos
    have hz : ∀ r, μ r = 0 := fun r => le_antisymm (hnpos r) (hp r)
    simp [hz] at hn
  let f := fun r => if 0 < μ r then r else s
  have hf (r) : 0 < μ (f r) := by unfold f; split <;> assumption
  let t' := fun r => t (f r)
  have hsame : Lower.law μ t' = Lower.law μ t := by
    funext X y
    unfold Lower.law
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : 0 < μ r
    · simp [t',f,hr]
    · simp [le_antisymm (not_lt.mp hr) (hp r)]
  have hr (r X) : finrank Bit ((t' r).space X) + budget m ≤ m.choose 3 := by
    rw [← Greedy.seen_eq_rank _ (ht (f r)) X]
    exact hall (f r) X (hf r)
  have hx := hl a Ω μ hp hn t' (fun r => ht (f r)) hr
  rw [hsame] at hx
  linarith only [hx,he]

end GP.Raw
