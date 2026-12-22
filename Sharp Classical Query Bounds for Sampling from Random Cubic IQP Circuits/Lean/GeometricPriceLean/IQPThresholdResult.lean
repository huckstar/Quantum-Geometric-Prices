import GeometricPriceLean.IQPThresholdModel

/-!
# Two-sided IQP threshold for guaranteed omissions

The constructive sampler and adaptive obstruction are uniform in the
choice of public terms. The bracketing constant can depend on the fixed
error tolerance. The numerical Gaussian certificate specializes the
result to one percent without any test hypothesis.
-/
noncomputable section
namespace GP.Sharp
open GP.Cubic GP.Paths GP.Adaptive GP.Threshold Filter Finset Asymptotics
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

variable {D : ℝ}
    (htest : ∀ {ε : ℝ}, 0 < ε →
      ∃ (g : ℝ → ℝ) (L R δ : ℝ), 0 < L ∧ 0 ≤ R ∧ 0 < δ ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x y, |g x-g y| ≤ L*|x-y|) ∧
      (∀ v, 1/4 - δ ≤ v → ∀ c, Pisier.K v g c ≤ R) ∧
      D - ε ≤ (∫ z, g z * z^2 ∂gaussianReal 0 1) - R)
    {δ : ℝ} (hd : 0 < δ) (hlt : δ < D)

include htest hd hlt in
theorem brackets :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop, ∀ a : Site m → Bit,
      (∃ s : Sampler m, lower (h m) C + reads m s ≤ m.choose 3 ∧ error a s ≤ δ) ∧
      (∀ s : Sampler m, upper (h m) C + reads m s ≤ m.choose 3 → (D+δ)/2 ≤ error a s) := by
  obtain ⟨C₁,h₁,hc⟩ := construct hd
  obtain ⟨C₂,_,hu⟩ := Upper.general htest (half_pos (sub_pos.mpr hlt))
  refine ⟨max C₁ C₂, h₁.trans (le_max_left _ _),?_⟩
  intro C hC
  filter_upwards [hc C ((le_max_left _ _).trans hC), hu C ((le_max_right _ _).trans hC)]
    with m ha hb
  intro a
  refine ⟨ha a,?_⟩
  intro s hs
  letI := s.inst
  have h := hb a s.Ω s.μ s.nonneg s.total s.t s.coord ((cost_iff s).mp hs)
  exact le_trans (show (D+δ)/2 ≤ D - (D-δ)/2 by linarith only) h

include htest hd hlt in
/-- The maximum attainable budget is bracketed uniformly over the public sign tables.
The lower witness is an actual randomized tree and the upper bound has a fixed gap. -/
theorem window :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop, ∀ a : ∀ m, Site m → Bit,
      lower (h m) C ≤ dOpt a δ m ∧ dOpt a δ m < upper (h m) C := by
  obtain ⟨C₀,h₀,hb⟩ := brackets htest hd hlt
  refine ⟨C₀,h₀,?_⟩
  intro C hC
  filter_upwards [hb C hC] with m hm
  intro a
  obtain ⟨⟨s,hs,he⟩,hu⟩ := hm (a m)
  have hcap := Nat.le_of_add_right_le hs
  have hnn : ∀ t, 0 ≤ err a m t := error_nonneg (a m)
  have hbdd (d : ℕ) : BddBelow (eligibleErrors reads (err a) m d) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact hnn t
  have hgood : best a m (lower (h m) C) ≤ δ :=
    (csInf_le (hbdd _) ⟨s,hs,rfl⟩).trans he
  have hbad (hupp : upper (h m) C ≤ m.choose 3) : δ < best a m (upper (h m) C) := by
    obtain ⟨t,ht⟩ := idle m
    have hne : (eligibleErrors reads (err a) m (upper (h m) C)).Nonempty :=
      ⟨_,t,show upper (h m) C + reads m t ≤ m.choose 3 by simpa [ht],rfl⟩
    refine lt_of_lt_of_le (show δ < (D+δ)/2 by linarith only [hlt]) (le_csInf hne ?_)
    rintro _ ⟨r,hr,rfl⟩
    exact hu r hr
  exact invert (bestError_mono hnn (idle m)) hcap hgood hbad

include htest hd hlt in
theorem sharp_below (a : ∀ m, Site m → Bit) :
    ((fun m => (dOpt a δ m : ℝ) - H m ^ 3 / 6) =O[atTop] (fun m => h m ^ 2)) ∧
    ((fun m => (dOpt a δ m : ℝ) - (h m ^ 3 / 6 + h m ^ 2 * Real.logb 2 (h m) / 2))
      =O[atTop] (fun m => h m ^ 2)) := by
  obtain ⟨C,hC,hb⟩ := brackets htest hd hlt
  refine first_transition (q:=reads) (err:=err a) hC (fun m => error_nonneg (a m)) idle ?_ ?_
  · filter_upwards [hb C le_rfl] with m hm
    exact (hm (a m)).1
  · filter_upwards [hb C le_rfl] with m hm
    exact ⟨(D+δ)/2,by linarith only [hlt],(hm (a m)).2⟩

theorem one_percent_window :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop, ∀ a : ∀ m, Site m → Bit,
      lower (h m) C ≤ dOpt a (1/100) m ∧ dOpt a (1/100) m < upper (h m) C :=
  window Flower.test (by norm_num) (by norm_num)

/-- The 1% threshold, with its leading coefficient and logarithmic correction. -/
theorem one_percent (a : ∀ m, Site m → Bit) :
    ((fun m => (dOpt a (1/100) m : ℝ) - H m ^ 3 / 6) =O[atTop] (fun m => h m ^ 2)) ∧
    ((fun m => (dOpt a (1/100) m : ℝ) -
      (h m ^ 3 / 6 + h m ^ 2 * Real.logb 2 (h m) / 2)) =O[atTop] (fun m => h m ^ 2)) :=
  sharp_below Flower.test (by norm_num) (by norm_num) a

end GP.Sharp
