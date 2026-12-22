import GeometricPriceLean.IQPAchieve
import GeometricPriceLean.IQPUpperConverse

/-!
# Sharp threshold for finite randomized adaptive samplers

The sampler is a probability mass function on a finite seed type together
with one adaptive coordinate-query tree per seed. TV is taken only after
forming the output law and the cost counts distinct coordinates on the
most expensive path, including the choice of seed. No complexity bound
is imposed on the computation between queries.
-/

noncomputable section
namespace GP.Sharp
open GP.Cubic GP.Paths GP.Adaptive GP.Threshold Filter Finset Asymptotics
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

structure Sampler (m : ℕ) where
  Ω : Type
  inst : Fintype Ω
  μ : Ω → ℝ
  t : Ω → Strategy Bit (Tape m) (Site m)
  nonneg : ∀ r, 0 ≤ μ r
  total : letI := inst; ∑ r, μ r = 1
  coord : ∀ r, Greedy.Coordinates (t r)

def reads (m : ℕ) (s : Sampler m) : ℕ :=
  letI := s.inst
  univ.sup (fun r => univ.sup (fun X => (Greedy.seen (s.t r) X).card))

def error {m : ℕ} (a : Site m → Bit) (s : Sampler m) : ℝ :=
  letI := s.inst
  𝔼 X, Cells.tv (Single.law a X) (Lower.law s.μ s.t X)

def err (a : ∀ m, Site m → Bit) (m : ℕ) (s : Sampler m) := error (a m) s

def best (a : ∀ m, Site m → Bit) := Threshold.bestError reads (err a)

def dOpt (a : ∀ m, Site m → Bit) (δ : ℝ) := Threshold.dOpt (best a) δ

theorem seed {m : ℕ} (s : Sampler m) : ∃ r, 0 < s.μ r := by
  letI := s.inst
  by_contra! hn
  have hz (r) := le_antisymm (hn r) (s.nonneg r)
  have hs : ∑ r, s.μ r = 1 := s.total
  simp [hz] at hs

theorem cost_iff {m d : ℕ} (s : Sampler m) :
    d + reads m s ≤ m.choose 3 ↔
      ∀ r X, (Greedy.seen (s.t r) X).card + d ≤ m.choose 3 := by
  letI := s.inst
  constructor
  · intro hc r X
    have h : (Greedy.seen (s.t r) X).card ≤ reads m s :=
      (le_sup (f := fun Y => (Greedy.seen (s.t r) Y).card) (mem_univ X)).trans
        (le_sup (f := fun i => univ.sup (fun Y => (Greedy.seen (s.t i) Y).card)) (mem_univ r))
    omega
  · intro hc
    have h : reads m s ≤ m.choose 3 - d := by
      unfold reads
      apply Finset.sup_le
      intro r _
      apply Finset.sup_le
      intro X _
      exact Nat.le_sub_of_add_le (hc r X)
    obtain ⟨r,_⟩ := seed s
    have h0 := hc r 0
    omega

theorem error_nonneg {m : ℕ} (a : Site m → Bit) (s : Sampler m) :
    0 ≤ error a s := by
  letI := s.inst
  refine expect_nonneg (fun X _ => ?_)
  unfold Cells.tv
  positivity

theorem idle (m : ℕ) : ∃ s, reads m s = 0 := by
  let f : Guess.Table m := fun _ => 0
  let t := fun _ : Unit => Guess.read (∅ : Finset (Triple m)).toList f
  let s : Sampler m := ⟨Unit,inferInstance,fun _ => 1,t,fun _ => zero_le_one,
    by simp,fun _ => Realize.read_coordinates _ _⟩
  refine ⟨s,Nat.eq_zero_of_le_zero ?_⟩
  unfold reads
  apply Finset.sup_le
  intro r _
  apply Finset.sup_le
  intro X _
  change (Greedy.seen (Guess.read (∅ : Finset (Triple m)).toList f) X).card ≤ 0
  rw [Realize.read_seen,card_empty]

theorem construct {δ : ℝ} (hd : 0 < δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop,
      ∀ a : Site m → Bit, ∃ s : Sampler m,
        lower (h m) C + reads m s ≤ m.choose 3 ∧ error a s ≤ δ := by
  obtain ⟨C₀,hC₀,h⟩ := Block.achieve hd
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  filter_upwards [h C hC] with m hm
  intro a
  obtain ⟨Ω,inst,μ,t,hμ,hn,ht,hb,_,he⟩ := hm a
  let s : Sampler m := ⟨Ω,inst,μ,t,hμ,hn,ht⟩
  exact ⟨s,(cost_iff s).mpr hb,he⟩

end GP.Sharp
