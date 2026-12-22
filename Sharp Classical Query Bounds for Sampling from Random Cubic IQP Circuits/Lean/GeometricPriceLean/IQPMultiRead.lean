import GeometricPriceLean.IQPMulti
import GeometricPriceLean.IQPOneLayer
import GeometricPriceLean.IQPGuess
import GeometricPriceLean.IQPLower

/-!
# A finite sampler for the multilayer input

With probability ρ the tree reads all n layers and returns the corresponding
entry of a private, pre-sampled output table. Otherwise it returns an independent
uniform site. Both the expected rank and the TV identity hold for every input.
-/

noncomputable section
namespace GP.Multi
open GP.Cubic GP.Paths GP.Adaptive Module Finset Filter
open GP.Guess (uniform uniform_sum)
open GP.Fibers (flatten)
open scoped BigOperators

variable {m n : ℕ}

abbrev Table (m n : ℕ) := Input m n → Site m
abbrev Seed (m n : ℕ) := Table m n ⊕ Site m
abbrev Coordinate (m n : ℕ) := Fin n × Triple m

def coordinate (i : Coordinate m n) : Dual Bit (Input m n) :=
  (LinearMap.proj i).comp (flatten m n).toLinearMap

def read : List (Coordinate m n) → ((Coordinate m n → Bit) → Site m) →
    Strategy Bit (Input m n) (Site m)
  | [], f => .leaf (f 0)
  | i::is, f => .ask (coordinate i) (fun b => read is (fun x => f (Function.update x i b)))

theorem read_output (l : List (Coordinate m n)) (f : (Coordinate m n → Bit) → Site m)
    (X : Input m n) :
    (read l f).output X = f (fun i => if i ∈ l then coordinate i X else 0) := by
  induction l generalizing f with
  | nil => simp [read, Strategy.output]; rfl
  | cons i l ih =>
    rw [read, Strategy.output, ih]
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem read_space (l : List (Coordinate m n)) (f : (Coordinate m n → Bit) → Site m)
    (X : Input m n) (j : Coordinate m n)
    (h : j ∈ l) : coordinate j ∈ (read l f).space X := by
  induction l generalizing f with
  | nil => simp at h
  | cons i l ih =>
    rw [read, Strategy.space]
    rcases List.mem_cons.mp h with rfl | hj
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · exact Submodule.mem_sup_right (ih _ hj)

def sampler : Seed m n → Strategy Bit (Input m n) (Site m)
  | .inl f => read Finset.univ.toList (f ∘ (flatten m n).symm)
  | .inr y => .leaf y

theorem full_output (f : Table m n) (X : Input m n) :
    (sampler (.inl f)).output X = f X := by
  rw [sampler, read_output]
  simp only [mem_toList, mem_univ, if_true, Function.comp_apply]
  change f ((flatten m n).symm (flatten m n X)) = f X
  rw [LinearEquiv.symm_apply_apply]

theorem full_space (f : Table m n) (X : Input m n) :
    (sampler (.inl f)).space X = ⊤ := by
  apply top_unique
  intro φ _
  by_contra hn
  obtain ⟨d,hd,hφ⟩ := Strategy.exists_direction _ X φ hn
  have hz : d = 0 := by
    apply (flatten m n).injective
    rw [map_zero]
    funext j
    exact (Submodule.mem_dualCoannihilator d).mp hd _
      (read_space Finset.univ.toList (f ∘ (flatten m n).symm) X j (by simp))
  exact hφ (by simp [hz])

theorem full_rank (f : Table m n) (X : Input m n) :
    finrank Bit (sampler (.inl f) |>.space X) = n * m.choose 3 := by
  rw [full_space, finrank_top, Subspace.dual_finrank_eq, (flatten m n).finrank_eq,
    Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, triple_card]

variable (a : Public m n) (ρ : ℝ)

def mixture (X : Input m n) (y : Site m) :=
  ρ * prob a X y + (1-ρ) * uniform m y

def tableMass (f : Table m n) := ∏ X, prob a X (f X)

theorem table_total : ∑ f, tableMass a f = 1 := by
  unfold tableMass
  rw [← Fintype.prod_sum (prob a)]
  exact prod_eq_one (fun X _ => (prob_normalized a X).2)

theorem table_marginal (X : Input m n) (y : Site m) :
    (∑ f : Table m n, tableMass a f * (if f X = y then 1 else 0)) = prob a X y := by
  let w := fun Z : Input m n => fun z : Site m =>
    prob a Z z * (if X = Z then (if z = y then 1 else 0) else 1)
  have hw (f : Table m n) :
      ∏ Z, w Z (f Z) = tableMass a f * (if f X = y then 1 else 0) := by
    unfold w tableMass
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq X (fun Z => if f Z = y then (1:ℝ) else 0)]
  have hs (Z : Input m n) : ∑ z, w Z z = if X = Z then prob a Z y else 1 := by
    by_cases h : X = Z
    · simp [w,h, mul_ite]
    · simp [w,h,(prob_normalized a Z).2]
  simp_rw [← hw]
  rw [← Fintype.prod_sum w]
  simp_rw [hs]
  exact Fintype.prod_ite_eq X (fun Z => prob a Z y)

def seedMass : Seed m n → ℝ
  | .inl f => ρ * tableMass a f
  | .inr y => (1-ρ) * uniform m y

theorem seed_nonnegative (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (r : Seed m n) : 0 ≤ seedMass a ρ r := by
  cases r with
  | inl f => exact mul_nonneg h₀ (prod_nonneg (fun X _ => (prob_normalized a X).1 (f X)))
  | inr y => exact mul_nonneg (sub_nonneg.mpr h₁) (by unfold uniform; positivity)

theorem seed_normalized : ∑ r, seedMass a ρ r = 1 := by
  rw [Fintype.sum_sum_type]
  simp_rw [seedMass, ← Finset.mul_sum, table_total,uniform_sum]
  ring

theorem sampler_law (X : Input m n) (y : Site m) :
    Lower.law (seedMass a ρ) sampler X y = mixture a ρ X y := by
  rw [Lower.law,Fintype.sum_sum_type,mixture]
  simp_rw [seedMass,full_output,mul_assoc, ← Finset.mul_sum,table_marginal]
  simp [sampler, Strategy.output, mul_ite]

theorem expected_rank (X : Input m n) :
    (∑ r : Seed m n, seedMass a ρ r * (finrank Bit ((sampler r).space X) : ℝ)) =
      ρ * ((n * m.choose 3 : ℕ) : ℝ) := by
  rw [Fintype.sum_sum_type]
  simp_rw [seedMass,full_rank, ← Finset.sum_mul, ← Finset.mul_sum,table_total]
  simp [sampler,Strategy.space]


/-- Exact implementation of the mixture with a finite distribution over
deterministic query trees. The rank calculation holds for every tape X. -/
theorem realization (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (∀ r, 0 ≤ seedMass a ρ r) ∧ (∑ r, seedMass a ρ r = 1) ∧
    (∀ X, (∑ r : Seed m n, seedMass a ρ r * (finrank Bit ((sampler r).space X) : ℝ)) =
      ρ * ((n * m.choose 3 : ℕ) : ℝ)) ∧
    Lower.law (seedMass a ρ) sampler = mixture a ρ :=
  ⟨seed_nonnegative a ρ h₀ h₁,seed_normalized a ρ,expected_rank a ρ,
    funext (fun X => funext (sampler_law a ρ X))⟩

theorem mixture_tv (h₁ : ρ ≤ 1) (X : Input m n) :
    Cells.tv (prob a X) (mixture a ρ X) =
      (1-ρ) * Cells.tv (prob a X) (uniform m) := by
  have he (y : Site m) : prob a X y - mixture a ρ X y =
      (1-ρ) * (prob a X y - uniform m y) := by unfold mixture; ring
  simp_rw [Cells.tv, he, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁),
    ← Finset.mul_sum, mul_div_assoc]

theorem sampler_tv (h₁ : ρ ≤ 1) :
    (𝔼 X, Cells.tv (prob a X) (Lower.law (seedMass a ρ) sampler X)) =
      (1-ρ) * (𝔼 X, Cells.tv (prob a X) (uniform m)) := by
  have hl : Lower.law (seedMass a ρ) sampler = mixture a ρ :=
    funext fun X => funext (sampler_law a ρ X)
  rw [hl]
  simp_rw [mixture_tv a ρ h₁, ← Finset.mul_expect]

/-- Any finite uniform-guess estimate immediately transfers to the sampler. -/
theorem sampler_error (h₁ : ρ ≤ 1) {ε : ℝ}
    (h : |(𝔼 X, Cells.tv (prob a X) (uniform m)) - OneLayer.τ| ≤ ε) :
    |(𝔼 X, Cells.tv (prob a X) (Lower.law (seedMass a ρ) sampler X)) -
      (1-ρ) * OneLayer.τ| ≤ (1-ρ) * ε := by
  rw [sampler_tv a ρ h₁, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h₁)

/-- Uniform convergence of the guessing error implies a strictly fractional
expected rank for every fixed improvement strictly below τ. -/
theorem gain (hunif : ∀ C ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (m:ℝ)^C → ∀ a : Public m n,
      |(𝔼 X, Cells.tv (prob a X) (uniform m)) - OneLayer.τ| ≤ ε)
    (C : ℝ) {γ : ℝ} (hγ : 0 < γ) (hτ : γ < OneLayer.τ) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ m : ℕ in atTop,
      ∀ n : ℕ, 0 < n → (n:ℝ) ≤ (m:ℝ)^C → ∀ a : Public m n,
      (∀ z, 0 ≤ seedMass a r z) ∧ (∑ z, seedMass a r z = 1) ∧
      (∀ X, (∑ z : Seed m n, seedMass a r z * (finrank Bit ((sampler z).space X) : ℝ)) =
        r * ((n * m.choose 3 : ℕ) : ℝ)) ∧
      (𝔼 X, Cells.tv (prob a X) (Lower.law (seedMass a r) sampler X)) ≤
        OneLayer.τ - γ := by
  have ht := hγ.trans hτ
  obtain ⟨r,hr,h1⟩ := exists_between (show γ / OneLayer.τ < 1 by
    rw [div_lt_iff₀ ht, one_mul]
    exact hτ)
  have hr0 := (div_pos hγ ht).trans hr
  have hr1 : 0 < 1-r := sub_pos.mpr h1
  have hgap : 0 < (OneLayer.τ - γ)/(1-r) - OneLayer.τ := by
    rw [sub_pos, lt_div_iff₀ hr1]
    linarith only [(div_lt_iff₀ ht).mp hr]
  refine ⟨r,⟨hr0,h1⟩,?_⟩
  filter_upwards [hunif C _ hgap] with m hm
  intro n hn hN a
  obtain ⟨hpos,htot,hrank,_⟩ := realization a r hr0.le h1.le
  refine ⟨hpos,htot,hrank,?_⟩
  rw [sampler_tv a r h1.le, mul_comm, ← le_div_iff₀ hr1]
  exact (sub_le_sub_iff_right OneLayer.τ).mp ((abs_le.mp (hm n hn hN a)).2)

end GP.Multi
