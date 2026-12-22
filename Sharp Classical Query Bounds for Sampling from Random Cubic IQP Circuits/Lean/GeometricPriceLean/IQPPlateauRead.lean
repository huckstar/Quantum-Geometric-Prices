import GeometricPriceLean.IQPPlateauPair
import GeometricPriceLean.IQPThresholdModel

/-!
# Sampling with all triples through a pair omitted

The seed consists of the chosen pair index and a random output table.
Only coordinates outside the omission family are queried. The table is
evaluated on the tape with all omitted triples set to zero.
-/
noncomputable section
namespace GP.Plateau
open GP.Cubic GP.Paths GP.Adaptive GP.Realize Finset
open scoped Classical BigOperators

variable {m : ℕ}

theorem pair_count (P : Finset (Fin m)) (hp : P.card = 2) :
    (known P).card + (m-2) = m.choose 3 := by
  let skipped := univ \ known P
  have hs (e : Triple m) : e ∈ skipped ↔ P ⊆ e.val := by simp [skipped,known]
  have hc : (Pᶜ : Finset (Fin m)).card = skipped.card := by
    refine card_bij (fun i hi => ⟨insert i P,by
      rw [card_insert_of_not_mem (mem_compl.mp hi),hp]⟩) ?_ ?_ ?_
    · exact fun i _ => (hs _).mpr (subset_insert _ _)
    · intro i hi j _ he
      exact (insert_inj (mem_compl.mp hi)).mp (congrArg Subtype.val he)
    · intro e he
      have hpe := (hs e).mp he
      have hdiff := card_sdiff_add_card_eq_card hpe
      rw [hp,e.property] at hdiff
      obtain ⟨i,hi⟩ := card_eq_one.mp (show (e.val \ P).card = 1 by omega)
      have hie : i ∈ e.val \ P := by simp [hi]
      refine ⟨i,mem_compl.mpr (mem_sdiff.mp hie).2,Subtype.ext ?_⟩
      change insert i P = e.val
      have h := sdiff_union_of_subset hpe
      rw [hi] at h
      simpa using h
  rw [card_compl,Fintype.card_fin,hp] at hc
  rw [hc,add_comm]
  exact (card_sdiff_add_card_eq_card (subset_univ (known P))).trans
    (card_univ.trans triple_card)

theorem build {J : Type} [Fintype J] [Nonempty J] (A : J → Finset (Fin m))
    (ha : ∀ j, (A j).card = 2) (g : J → Tape m → Site m → ℝ)
    (hg : ∀ j X y, 0 < g j X y)
    (hknown : ∀ j X y, g j (complete (A j) X) y = g j X y) :
    ∃ s : Sharp.Sampler m, (m-2) + Sharp.reads m s ≤ m.choose 3 ∧
      (letI := s.inst; Lower.law s.μ s.t = Masks.law g) := by
  let Q := fun j X => Cells.normalize (g j X)
  have hq (j X) : ∑ y, Q j X y = 1 := (Cells.normalize_probability (hg j X)).2
  have hp (j X y) : 0 < Q j X y := (Cells.normalize_probability (hg j X)).1 y
  have hc (j X) : Q j (complete (A j) X) = Q j X :=
    congrArg Cells.normalize (funext (hknown j X))
  let Ω := J × Guess.Table m
  let μ := fun r : Ω => (Fintype.card J:ℝ)⁻¹ * tableMass (Q r.1) r.2
  let t := fun r : Ω => Guess.read (known (A r.1)).toList r.2
  have hn : ∑ r, μ r = 1 := by
    have hj : (Fintype.card J:ℝ) ≠ 0 := by positivity
    unfold μ Ω
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,table_total (hq _)]
    simp [hj]
  have hμ (r : Ω) : 0 ≤ μ r := mul_nonneg (by positivity)
    (prod_nonneg fun X _ => (hp _ X _).le)
  let s : Sharp.Sampler m := ⟨Ω,inferInstance,μ,t,hμ,hn,fun _ => read_coordinates _ _⟩
  refine ⟨s,(Sharp.cost_iff s).mpr ?_,?_⟩
  · intro r X
    change (Greedy.seen (Guess.read (known (A r.1)).toList r.2) X).card + (m-2) ≤ m.choose 3
    rw [read_seen,pair_count _ (ha r.1)]
  · change Lower.law μ t = Masks.law g
    funext X y
    have ho (j : J) (f : Guess.Table m) :
        (Guess.read (known (A j)).toList f).output X = f (complete (A j) X) := by
      rw [Guess.read_output]
      apply congrArg f
      funext i
      by_cases hj : i ∈ known (A j) <;> simp [complete,hj]
    unfold Lower.law Masks.law μ t Ω
    rw [Fintype.sum_prod_type]
    simp_rw [ho,mul_assoc,← Finset.mul_sum,table_marginal (hq _),hc,
      Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
    rfl

end GP.Plateau
