import GeometricPriceLean.IQPThresholdResult

/-! Uniform one-sided error limits for the slowly growing window in
Theorem 1. The upper bound on the error below the window uses actual
samplers. The converse above it requires only a separating family of
tests and applies to all larger feasible budgets. -/
noncomputable section
namespace GP.Sharp
open GP.Cubic GP.Paths GP.Adaptive GP.Threshold Filter Finset
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators

def margin (m : ℕ) := Real.logb 2 (Real.logb 2 (h m))

def dMinus (m : ℕ) := lower (h m) (margin m)

def dPlus (m : ℕ) := upper (h m) (2*margin m)

theorem margin_grows : Tendsto margin atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp h_tendsto)

theorem sampler_bound {m : ℕ} (a : Site m → Bit) (s : Sampler m) :
    error a s ≤ 1 := by
  letI := s.inst
  apply expect_le univ_nonempty
  intro X _
  have hn := Single.normalized a X
  have hp (y : Site m) : 0 ≤ Lower.law s.μ s.t X y := by
    refine sum_nonneg (fun r _ => mul_nonneg (s.nonneg r) ?_)
    split <;> norm_num
  have ht : ∑ y, |Single.law a X y - Lower.law s.μ s.t X y| ≤
      ∑ y, (Single.law a X y + Lower.law s.μ s.t X y) := by
    refine sum_le_sum ?_
    intro y _
    simpa only [abs_of_nonneg (hn.1 y),abs_of_nonneg (hp y)] using
      abs_sub (Single.law a X y) (Lower.law s.μ s.t X y)
  rw [sum_add_distrib,hn.2,Lower.law_sum s.μ s.total s.t X] at ht
  unfold Cells.tv
  linarith only [ht]

private theorem best_bdd (a : ∀ m, Site m → Bit) (m d : ℕ) :
    BddBelow (eligibleErrors reads (err a) m d) := by
  refine ⟨0,?_⟩
  rintro _ ⟨s,_,rfl⟩
  exact error_nonneg _ _

private theorem best_nonempty (a : ∀ m, Site m → Bit) (m d : ℕ) (hd : d ≤ m.choose 3) :
    (eligibleErrors reads (err a) m d).Nonempty := by
  obtain ⟨s,hs⟩ := idle m
  exact ⟨_,s,show d + reads m s ≤ m.choose 3 by simpa [hs],rfl⟩

theorem best_range (a : ∀ m, Site m → Bit) (m d : ℕ) (hd : d ≤ m.choose 3) :
    0 ≤ best a m d ∧ best a m d ≤ 1 := by
  have hne := best_nonempty a m d hd
  constructor
  · refine le_csInf hne ?_
    rintro _ ⟨s,_,rfl⟩
    exact error_nonneg _ _
  · obtain ⟨_,s,hs,rfl⟩ := hne
    exact (csInf_le (best_bdd a m d) ⟨s,hs,rfl⟩).trans (sampler_bound _ s)

theorem vanishes {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ∀ m, Site m → Bit) (d : ℕ),
      d ≤ dMinus m → 0 ≤ best a m d ∧ best a m d ≤ ε := by
  obtain ⟨C,_,h⟩ := construct he
  filter_upwards [h C le_rfl,margin_grows.eventually_ge_atTop C] with m hm hmar
  intro a d hd
  obtain ⟨s,hs,he'⟩ := hm (a m)
  have hle : d ≤ lower (Threshold.h m) C :=
    hd.trans (Nat.choose_le_choose 3 (Nat.floor_mono (sub_le_sub_left hmar _)))
  have hb := (Nat.add_le_add_right hle (reads m s)).trans hs
  exact ⟨(best_range a m d (Nat.le_of_add_right_le hb)).1,
    (csInf_le (best_bdd a m d) ⟨s,hb,rfl⟩).trans he'⟩

theorem limit_zero (a : ∀ m, Site m → Bit) (d : ℕ → ℕ)
    (hd : ∀ᶠ m in atTop, d m ≤ dMinus m) :
    Tendsto (fun m => best a m (d m)) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [hd,vanishes (half_pos he)] with m hm h
  obtain ⟨hn,hb⟩ := h a (d m) hm
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn]
  exact hb.trans_lt (half_lt_self he)

variable {D : ℝ}
    (htest : ∀ {ε : ℝ}, 0 < ε →
      ∃ (g : ℝ → ℝ) (L R δ : ℝ), 0 < L ∧ 0 ≤ R ∧ 0 < δ ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x y, |g x-g y| ≤ L*|x-y|) ∧
      (∀ v, 1/4 - δ ≤ v → ∀ c, Pisier.K v g c ≤ R) ∧
      D - ε ≤ (∫ z, g z * z^2 ∂gaussianReal 0 1) - R)

include htest in
theorem profile_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ∀ m, Site m → Bit) (d : ℕ),
      dPlus m ≤ d → d ≤ m.choose 3 → D - ε ≤ best a m d := by
  obtain ⟨C,hC,h⟩ := Upper.general htest he
  filter_upwards [h C le_rfl,margin_grows.eventually_ge_atTop C] with m hm hmar
  intro a d hd hcap
  have hle : upper (Threshold.h m) C ≤ d :=
    le_trans (Nat.choose_le_choose 3 (Nat.ceil_mono (add_le_add le_rfl
      (show C ≤ 2*margin m by linarith only [hC,hmar])))) hd
  refine le_csInf (best_nonempty a m d hcap) ?_
  rintro _ ⟨s,hs,rfl⟩
  letI := s.inst
  apply hm (a m) s.Ω s.μ s.nonneg s.total s.t s.coord
  exact (cost_iff s).mp ((Nat.add_le_add_right hle (reads m s)).trans hs)

include htest in
theorem liminf_lower (a : ∀ m, Site m → Bit) (d : ℕ → ℕ)
    (hd : ∀ᶠ m in atTop, dPlus m ≤ d m ∧ d m ≤ m.choose 3) :
    D ≤ liminf (fun m => best a m (d m)) atTop := by
  have hbo := hd.mono (fun m hm => (best_range a m (d m) hm.2).2)
  have hco := (isBoundedUnder_of_eventually_le hbo).isCoboundedUnder_ge
  apply le_of_forall_lt
  intro y hy
  refine lt_of_lt_of_le (show y < D - (D-y)/2 by linarith only [hy]) (le_liminf_of_le hco ?_)
  filter_upwards [hd, profile_lower htest (half_pos (sub_pos.mpr hy))] with m hm h
  exact h a (d m) hm.1 hm.2

theorem numerical_liminf (a : ∀ m, Site m → Bit) (d : ℕ → ℕ)
    (hd : ∀ᶠ m in atTop, dPlus m ≤ d m ∧ d m ≤ m.choose 3) :
    0.01302 ≤ liminf (fun m => best a m (d m)) atTop :=
  liminf_lower Flower.test a d hd

end GP.Sharp
