import GeometricPriceLean.IQPGuess
import GeometricPriceLean.IQPLower

/-! A finite randomized linear-query strategy attaining the mixture bound.
On the expensive branch the private seed contains a table with one
pre-sampled output per possible input. Its law is input independent.
Only linear-query rank is charged in this model. -/

noncomputable section
namespace GP.Guess
open GP.Cubic GP.Paths GP.Adaptive Module Finset

variable {m : ℕ}

abbrev Table (m : ℕ) := Tape m → Site m
abbrev Seed (m : ℕ) := Table m ⊕ Site m

def read : List (Triple m) → Table m → Strategy Bit (Tape m) (Site m)
  | [], f => .leaf (f 0)
  | i::is, f => .ask (LinearMap.proj i) (fun b => read is (fun x => f (Function.update x i b)))

theorem read_output (l : List (Triple m)) (f : Table m) (X : Tape m) :
    (read l f).output X = f (fun i => if i ∈ l then X i else 0) := by
  induction l generalizing f with
  | nil => simp [read,Strategy.output]; rfl
  | cons i l ih =>
    rw [read,Strategy.output,ih]
    apply congrArg f
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem read_space (l : List (Triple m)) (f : Table m) (X : Tape m) (j : Triple m)
    (h : j ∈ l) : (LinearMap.proj j : Dual Bit (Tape m)) ∈ (read l f).space X := by
  induction l generalizing f with
  | nil => simp at h
  | cons i l ih =>
    rw [read,Strategy.space]
    rcases List.mem_cons.mp h with rfl | hj
    · exact Submodule.mem_sup_left (Submodule.subset_span (by simp))
    · exact Submodule.mem_sup_right (ih _ hj)

def sampler : Seed m → Strategy Bit (Tape m) (Site m)
  | .inl f => read Finset.univ.toList f
  | .inr y => .leaf y

theorem full_space (f : Table m) (X : Tape m) :
    (sampler (.inl f)).space X = ⊤ := by
  apply top_unique
  intro φ _
  by_contra hn
  obtain ⟨d,hd,hφ⟩ := Strategy.exists_direction _ X φ hn
  have hz : d = 0 := by
    funext j
    exact (Submodule.mem_dualCoannihilator d).mp hd _
      (read_space Finset.univ.toList f X j (by simp))
  exact hφ (by simp [hz])

theorem full_rank (f : Table m) (X : Tape m) :
    finrank Bit (sampler (.inl f) |>.space X) = m.choose 3 := by
  rw [full_space,finrank_top,Subspace.dual_finrank_eq, Module.finrank_pi, triple_card]


variable (p : Site m → Bit) (ρ : ℝ)

def tableMass (f : Table m) := ∏ X, Single.law p X (f X)

theorem table_total : ∑ f, tableMass p f = 1 := by
  unfold tableMass
  rw [← Fintype.prod_sum (Single.law p)]
  exact prod_eq_one (fun X _ => (Single.normalized p X).2)

theorem table_marginal (X : Tape m) (y : Site m) :
    (∑ f : Table m, tableMass p f * (if f X = y then 1 else 0)) = Single.law p X y := by
  let w := fun Z : Tape m => fun z : Site m =>
    Single.law p Z z * (if X = Z then (if z = y then 1 else 0) else 1)
  have hw (f : Table m) :
      ∏ Z, w Z (f Z) = tableMass p f * (if f X = y then 1 else 0) := by
    unfold w tableMass
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq X (fun Z => if f Z = y then (1:ℝ) else 0)]
  have hs (Z : Tape m) : ∑ z, w Z z = if X = Z then Single.law p Z y else 1 := by
    by_cases h : X = Z
    · simp [w,h, mul_ite]
    · simp [w,h,(Single.normalized p Z).2]
  simp_rw [← hw]
  rw [← Fintype.prod_sum w]
  simp_rw [hs]
  exact Fintype.prod_ite_eq X (fun Z => Single.law p Z y)

def seedMass : Seed m → ℝ
  | .inl f => ρ * tableMass p f
  | .inr y => (1-ρ) * uniform m y

theorem seed_nonnegative (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (r : Seed m) : 0 ≤ seedMass p ρ r := by
  cases r with
  | inl f => exact mul_nonneg h₀ (prod_nonneg (fun X _ => (Single.normalized p X).1 (f X)))
  | inr y => exact mul_nonneg (sub_nonneg.mpr h₁) (by unfold uniform; positivity)

theorem seed_normalized : ∑ r, seedMass p ρ r = 1 := by
  rw [Fintype.sum_sum_type]
  simp_rw [seedMass, ← Finset.mul_sum, table_total,uniform_sum]
  ring

theorem sampler_law (X : Tape m) (y : Site m) :
    Lower.law (seedMass p ρ) sampler X y = mixture p ρ X y := by
  have ho (f : Table m) : (sampler (.inl f)).output X = f X := by
    rw [sampler,read_output]
    simp
  rw [Lower.law,Fintype.sum_sum_type,mixture]
  simp_rw [seedMass,ho,mul_assoc, ← Finset.mul_sum,table_marginal]
  simp [sampler, Strategy.output, mul_ite]

theorem expected_rank (X : Tape m) :
    (∑ r : Seed m, seedMass p ρ r * (finrank Bit ((sampler r).space X) : ℝ)) =
      ρ * (m.choose 3 : ℝ) := by
  rw [Fintype.sum_sum_type]
  simp_rw [seedMass,full_rank, ← Finset.sum_mul, ← Finset.mul_sum,table_total]
  simp [sampler,Strategy.space]


/-- Exact implementation of the mixture with a finite distribution over
deterministic query trees. The rank calculation holds for every tape X. -/
theorem realization (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (∀ r, 0 ≤ seedMass p ρ r) ∧ (∑ r, seedMass p ρ r = 1) ∧
    (∀ X, (∑ r : Seed m, seedMass p ρ r * (finrank Bit ((sampler r).space X) : ℝ)) =
      ρ * (m.choose 3 : ℝ)) ∧
    Lower.law (seedMass p ρ) sampler = mixture p ρ :=
  ⟨seed_nonnegative p ρ h₀ h₁,seed_normalized p ρ,expected_rank p ρ,
    funext (fun X => funext (sampler_law p ρ X))⟩

open Filter ProbabilityTheory
open scoped BigOperators

/-- Expected TV on the random cubic input tends to (1−ρ)τ. -/
theorem sampler_convergence (s : ∀ m, Site m → Bit) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    Tendsto (fun m => 𝔼 X, Cells.tv (Single.law (s m) X)
      (Lower.law (seedMass (s m) ρ) sampler X)) atTop
        (nhds ((1-ρ) * (2 * gaussianPDFReal 0 1 1))) := by
  have he (m : ℕ) := (realization (s m) ρ h₀ h₁).2.2.2
  simp_rw [he]
  exact mixture_convergence s h₁


/-- Every fixed target gain strictly below τ is attained with a strictly
fractional expected rank for all large m and all public signs. -/
theorem gain {γ : ℝ} (hγ : 0 < γ) (hτ : γ < 2 * gaussianPDFReal 0 1 1) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∀ᶠ k : ℕ in atTop, ∀ a : Site k → Bit,
      (∀ z, 0 ≤ seedMass a r z) ∧ (∑ z, seedMass a r z = 1) ∧
      (∀ X, (∑ z : Seed k, seedMass a r z * (finrank Bit ((sampler z).space X) : ℝ)) =
        r * (k.choose 3 : ℝ)) ∧
      (𝔼 X, Cells.tv (Single.law a X) (Lower.law (seedMass a r) sampler X)) ≤
        2 * gaussianPDFReal 0 1 1 - γ := by
  let τ := 2 * gaussianPDFReal 0 1 1
  have ht : 0 < τ := hγ.trans hτ
  obtain ⟨r,hr,h1⟩ := exists_between (show γ / τ < 1 by
    rw [div_lt_iff₀ ht,one_mul]
    exact hτ)
  have hr0 := (div_pos hγ ht).trans hr
  have hgap : (1-r) * (τ+0) < τ-γ := by linarith only [(div_lt_iff₀ ht).mp hr]
  have he := ((error_zero.comp Comparison.size_grows).const_add τ).const_mul (1-r)
  refine ⟨r,⟨hr0,h1⟩,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds hgap),
    Comparison.size_grows.eventually (eventually_ge_atTop 64)] with k hk hu
  intro a
  obtain ⟨hpos,htot,hrank,hlaw⟩ := realization a r hr0.le h1.le
  refine ⟨hpos,htot,hrank,?_⟩
  rw [hlaw]
  simp_rw [mixture_tv _ h1.le, ← Finset.mul_expect]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h1.le)) hk.le
  have hb := estimate a _ hu (by rw [Comparison.size_power]; norm_num)
  change _ ≤ 2 * gaussianPDFReal 0 1 1 + error (Comparison.size k)
  linarith only [(abs_le.mp hb).2]

end GP.Guess
