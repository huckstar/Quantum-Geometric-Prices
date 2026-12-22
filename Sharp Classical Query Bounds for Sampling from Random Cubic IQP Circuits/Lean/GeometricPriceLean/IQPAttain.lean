import GeometricPriceLean.IQPThresholdModel
import Mathlib.Analysis.Convex.Topology

/-!
# Attainment of the finite-query optimum

A legal deterministic tree induces one of finitely many input-label maps.
Any finite seed law pushes forward to the simplex on these maps. Conversely
each map has one legal witnessing tree, so every point of that compact
simplex is realized at the same budget. Total variation is continuous.
-/

noncomputable section
namespace GP.Sharp
open GP.Cubic GP.Paths GP.Adaptive GP.Threshold Finset
open scoped Classical BigOperators

/-- The finite collection of deterministic responses compatible with
the given omission budget. Repeated or redundant queries are allowed. -/
abbrev Response (m d : ℕ) := {f : Tape m → Site m //
    ∃ t : Strategy Bit (Tape m) (Site m), Greedy.Coordinates t ∧
    (∀ X, (Greedy.seen t X).card + d ≤ m.choose 3) ∧ t.output = f}

variable {m d : ℕ}

private def representative (f : Response m d) :=
  f.property.choose

private theorem rep_spec (f : Response m d) :
    Greedy.Coordinates (representative f) ∧
    (∀ X, (Greedy.seen (representative f) X).card + d ≤ m.choose 3) ∧
    (representative f).output = f.val :=
  f.property.choose_spec

private def push {ι J : Type} [Fintype ι] (μ : ι → ℝ) (r : ι → J) (j : J) :=
  ∑ i, if r i = j then μ i else 0

private theorem push_sum {ι J : Type} [Fintype ι] [Fintype J]
    (μ : ι → ℝ) (r : ι → J) (g : J → ℝ) :
    ∑ j, push μ r j * g j = ∑ i, μ i * g (r i) := by
  unfold push
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

private theorem push_simplex {ι J : Type} [Fintype ι] [Fintype J]
    (μ : ι → ℝ) (r : ι → J) (hp : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1) :
    push μ r ∈ stdSimplex ℝ J := by
  constructor
  · exact fun j => sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl
  · simpa only [mul_one,hm] using push_sum μ r (fun _ => 1)

private def objective (a : Site m → Bit) (w : Response m d → ℝ) :=
  𝔼 X, Cells.tv (Single.law a X) (Lower.law w representative X)

private theorem objective_continuous (a : Site m → Bit) :
    Continuous (objective (d:=d) a) := by
  unfold objective Cells.tv Lower.law
  simp only [Fintype.expect_eq_sum_div_card]
  fun_prop

/-- Pushing seeds to deterministic responses preserves the mixed law,
even when distinct seed values produce the same response. -/
theorem compact_errors (a : ∀ m, Site m → Bit) (m d : ℕ) :
    IsCompact (eligibleErrors reads (err a) m d) := by
  have he : eligibleErrors reads (err a) m d =
      objective (a m) '' stdSimplex ℝ (Response m d) := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      letI := s.inst
      have hcost := (cost_iff s).mp (show d + reads m s ≤ m.choose 3 from hs)
      let r : s.Ω → Response m d := fun i =>
        ⟨(s.t i).output,s.t i,s.coord i,hcost i,rfl⟩
      refine ⟨push s.μ r,push_simplex s.μ r s.nonneg s.total,?_⟩
      have heq : Lower.law (push s.μ r) representative = Lower.law s.μ s.t := by
        funext X y
        unfold Lower.law
        refine Eq.trans (push_sum s.μ r _) ?_
        refine sum_congr rfl fun i _ => ?_
        rw [(rep_spec (r i)).2.2]
      rw [objective,heq]
      rfl
    · rintro ⟨w,hw,rfl⟩
      let s : Sampler m := ⟨Response m d, inferInstance,w,representative,hw.1,hw.2,
        fun f => (rep_spec f).1⟩
      exact ⟨s,(cost_iff s).mpr (fun f => (rep_spec f).2.1),rfl⟩
  rw [he]
  exact (isCompact_stdSimplex _).image (objective_continuous _)

/-- At every feasible budget the best TV is achieved by a finite law
on admissible adaptive trees. -/
theorem attain (a : ∀ m, Site m → Bit) (m d : ℕ) (hd : d ≤ m.choose 3) :
    ∃ s : Sampler m, d + reads m s ≤ m.choose 3 ∧ err a m s = best a m d := by
  obtain ⟨s,hs⟩ := idle m
  have he : (eligibleErrors reads (err a) m d).Nonempty :=
    ⟨err a m s,s,show d + reads m s ≤ m.choose 3 by simpa only [hs,add_zero] using hd,rfl⟩
  exact (compact_errors a m d).sInf_mem he

end GP.Sharp
