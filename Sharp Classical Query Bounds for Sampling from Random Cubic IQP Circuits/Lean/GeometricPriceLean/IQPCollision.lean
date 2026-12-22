import GeometricPriceLean.IQPFibers
import GeometricPriceLean.IQPCubic
import GeometricPriceLean.IQPDimension

/-!
# Squared bias of a common kernel

The character average is a collision probability for the cubic evaluation
map. The incidence estimate below specializes the fiber theorem to the full
family of triples on each layer.
-/

namespace GP.Fibers
open Finset Module GP.Adaptive GP.Paths GP.Cubic
open scoped Classical BigOperators
noncomputable section

variable {ι E : Type} [Fintype ι] [Fintype E]
variable (w : E → Finset ι) (U : Submodule Bit (E → Bit)) [Fintype U]

def bias (b : E → Bit) := 𝔼 x : ι → Bit, paritySign (evaluate w x b)

def evaluation (x : ι → Bit) : Dual Bit U :=
  (row (fun e => ∏ i ∈ w e, x i)).comp U.subtype

omit [Fintype ι] [Fintype U] in
theorem evaluation_apply (x : ι → Bit) (b : U) :
    evaluation w U x b = evaluate w x b.val := by
  simp only [evaluation, LinearMap.comp_apply, row_eval, Submodule.subtype_apply, evaluate]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [Fintype U] in
theorem mem_fiber (x y : ι → Bit) :
    y ∈ fiber w U (evaluation w U x) ↔ ∀ b : U, evaluate w y b.val = evaluation w U x b := by
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

/-- Binary character orthogonality identifies the fiber indicator. -/
theorem collision_test (x y : ι → Bit) :
    (𝔼 b : U, paritySign (evaluate w x b.val) * paritySign (evaluate w y b.val)) =
    if y ∈ fiber w U (evaluation w U x) then (1 : ℝ) else 0 := by
  by_cases hy : y ∈ fiber w U (evaluation w U x)
  · rw [if_pos hy]
    have he (b : U) : evaluate w y b.val = evaluate w x b.val :=
      ((mem_fiber w U x y).mp hy b).trans (evaluation_apply w U x b)
    simp_rw [he, ← sq, sign_sq, Fintype.expect_const]
  · rw [if_neg hy]
    let f := evaluation w U x + evaluation w U y
    have hn : f ≠ 0 := by
      intro h
      apply hy
      apply (mem_fiber w U x y).mpr
      intro b
      rw [← evaluation_apply]
      have hh : evaluation w U x b + evaluation w U y b = 0 := LinearMap.congr_fun h b
      rcases Counting.bit (evaluation w U x b) with h1 | h1 <;>
        rcases Counting.bit (evaluation w U y b) with h2 | h2 <;>
          simp_all only [h1, h2, zero_add, add_zero, one_ne_zero]
    simp_rw [← sign_add, ← evaluation_apply w U]
    rw [Fintype.expect_eq_sum_div_card]
    change (∑ b : U, paritySign (f b)) / _ = 0
    rw [sign_sum f hn, zero_div]

/-- The average square is exactly the probability of a collision between
the evaluations of two independent site vectors. -/
theorem bias_collision :
    (𝔼 b : U, bias w b.val ^ 2) =
    𝔼 x : ι → Bit, ((fiber w U (evaluation w U x)).card : ℝ) / 2^(Fintype.card ι) := by
  simp only [bias, sq, expect_mul, mul_expect]
  rw [expect_comm]
  refine expect_congr rfl ?_
  intro x _
  rw [expect_comm]
  have hswap (b : U) (y : ι → Bit) := mul_comm (paritySign (evaluate w y b.val))
    (paritySign (evaluate w x b.val))
  simp_rw [hswap, collision_test]
  rw [Fintype.expect_eq_sum_div_card, sum_boole]
  simp [Fintype.card_fun, Bit, ZMod.card]

theorem bias_bound (hw : Function.Injective w) (hthree : ∀ e, (w e).card = 3)
    {D : ℕ} (hd : 0 < D) (hD : ∀ i : ι, (univ.filter (fun e => i ∈ w e)).card ≤ D) :
    (𝔼 b : U, bias w b.val ^ 2) ≤
      (7/8 : ℝ) ^ ((finrank Bit U : ℝ) / (3 * (D : ℝ))) := by
  rw [bias_collision]
  exact expect_le univ_nonempty (fun x _ => fiber_density w U hw hthree hd hD (evaluation w U x))

variable {m n : ℕ}

/-- Deleting the prescribed vertex injects incident triples into the
two-element subsets of the remaining m-1 vertices. -/
theorem incidence (i : Fin m) :
    (univ.filter (fun e : Triple m => i ∈ e.val)).card ≤ (m-1).choose 2 := by
  let R := (univ : Finset (Fin m)).erase i
  have hc : (R.powersetCard 2).card = (m-1).choose 2 := by
    rw [card_powersetCard, show R = univ.erase i from rfl, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  rw [← hc]
  refine card_le_card_of_injOn (fun e : Triple m => e.val.erase i) ?_ ?_
  · intro e he
    have hi := (mem_filter.mp he).2
    refine mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _), ?_⟩
    rw [card_erase_of_mem hi, e.property]
  · intro a ha b hb h
    have he := congrArg (insert i) h
    dsimp only at he
    rw [insert_erase (mem_filter.mp ha).2, insert_erase (mem_filter.mp hb).2] at he
    exact Subtype.ext he

def singleBias (b : Tape m) := 𝔼 x : Site m, paritySign (row (cube x) b)

theorem single_eq (b : Tape m) :
    singleBias b = bias (fun e : Triple m => e.val) b := by
  unfold singleBias bias
  refine expect_congr (by ext z; simp) ?_
  intro x _
  apply congrArg paritySign
  rw [row_eval, evaluate]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

/-- A one-layer common kernel satisfies the squared-bias hypothesis
of the fixed-sketch TV bound. -/
theorem one_bias (V : Submodule Bit (Tape m)) [Fintype V] (hm : 3 ≤ m) :
    (𝔼 b : V, singleBias b.val ^ 2) ≤
      (7/8 : ℝ) ^ ((finrank Bit V : ℝ) / GP.Fixed.width m) := by
  simp_rw [single_eq]
  refine bias_bound (D := (m-1).choose 2) _ V Subtype.val_injective (fun e => e.property)
    (Nat.choose_pos (by omega)) ?_
  intro i
  refine le_trans ?_ (incidence i)
  apply le_of_eq
  congr 2


/-- Variables on different layers have disjoint labels. -/
def layered (m n : ℕ) (e : Fin n × Triple m) : Finset (Fin n × Fin m) :=
  e.2.val.map ⟨fun i => (e.1,i), fun _ _ h => congrArg Prod.snd h⟩

theorem mem_layered {v : Fin n × Fin m} {e : Fin n × Triple m} :
    v ∈ layered m n e ↔ e.1 = v.1 ∧ v.2 ∈ e.2.val := by
  rcases v with ⟨l,i⟩
  simp [layered, and_comm]

theorem layered_injective : Function.Injective (layered m n) := by
  intro a b h
  have ha : 0 < a.2.val.card := by rw [a.2.property]; decide
  obtain ⟨i,hi⟩ := card_pos.mp ha
  have he : (a.1,i) ∈ layered m n b := h ▸ mem_layered.mpr ⟨rfl,hi⟩
  have h1 : b.1 = a.1 := (mem_layered.mp he).1
  refine Prod.ext h1.symm (Subtype.ext ?_)
  ext j
  have hf := congrArg (fun s => (a.1,j) ∈ s) h
  simpa [mem_layered, h1] using hf

theorem incidence_layer (v : Fin n × Fin m) :
    (univ.filter (fun e => v ∈ layered m n e)).card ≤ (m-1).choose 2 := by
  refine le_trans ?_ (incidence v.2)
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _, (mem_layered.mp (mem_filter.mp he).2).2⟩
  · intro a ha b hb h
    exact Prod.ext ((mem_layered.mp (mem_filter.mp ha).2).1.trans
      (mem_layered.mp (mem_filter.mp hb).2).1.symm) h

def flatten (m n : ℕ) : Input m n ≃ₗ[Bit] (Fin n × Triple m → Bit) :=
  (LinearEquiv.curry Bit Bit (Fin n) (Triple m)).symm

theorem bias_eq (b : Input m n) :
    bias (layered m n) (flatten m n b) = ∏ i, singleBias (b i) := by
  unfold bias singleBias
  trans (𝔼 x : Fin n × Fin m → Bit, paritySign (evaluate (layered m n) x (flatten m n b)))
  · exact expect_congr (by ext z; simp) (fun _ _ => rfl)
  refine Eq.trans (Fintype.expect_equiv (Equiv.curry (Fin n) (Fin m) Bit) _
    (fun x : Fin n → Site m => ∏ i, paritySign (row (cube (x i)) (b i))) ?_) ?_
  · intro x
    dsimp only
    rw [sign_prod, evaluate, Fintype.sum_prod_type]
    apply congrArg paritySign
    apply sum_congr rfl
    intro i _
    rw [row_eval]
    apply sum_congr rfl
    intro t _
    rw [layered, prod_map, mul_comm]
    rfl
  · simp_rw [Fintype.expect_eq_sum_div_card]
    rw [prod_div_distrib, Fintype.prod_sum]
    simp [Fintype.card_fun]


/-- Squared product bias for an arbitrary subspace of all layer inputs.
The common kernel may correlate coefficients across different layers. -/
theorem layered_bias (V : Submodule Bit (Input m n)) [Fintype V] (hm : 3 ≤ m) :
    (𝔼 b : V, (∏ i, singleBias (b.val i)) ^ 2) ≤
      (7/8 : ℝ) ^ ((finrank Bit V : ℝ) / GP.Fixed.width m) := by
  let e := Submodule.equivMapOfInjective (flatten m n) (flatten m n).injective V
  have hi (v : Fin n × Fin m) := incidence_layer v
  have h := bias_bound (D := (m-1).choose 2) (layered m n)
    (V.map (flatten m n)) layered_injective
    (fun t => by rw [layered, card_map, t.2.property])
    (Nat.choose_pos (by omega)) (fun v => by convert hi v using 1; congr 2)
  rw [← e.finrank_eq] at h
  refine le_trans (le_of_eq ?_) h
  exact Fintype.expect_equiv e.toEquiv _ _ (fun b => by rw [← bias_eq]; rfl)

end
end GP.Fibers

