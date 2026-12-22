import GeometricPriceLean.IQPSharp
import GeometricPriceLean.IQPFeasible

/-! Comparing the best adaptive budget with the best strategy using an
input-independent list of queries for each random seed. -/
noncomputable section
namespace GP.Sharp
open GP.Cubic GP.Paths GP.Adaptive GP.Threshold Filter Asymptotics Finset
open scoped Classical BigOperators

def Fixed {m : ℕ} (s : Sampler m) : Prop :=
  ∀ r, ∃ (S : Finset (Triple m)) (f : Guess.Table m), s.t r = Guess.read S.toList f

def possible (a : ∀ m, Site m → Bit) (δ : ℝ) (m d : ℕ) : Prop :=
  ∃ s : Sampler m, Fixed s ∧ d + reads m s ≤ m.choose 3 ∧ err a m s ≤ δ

def fixedOpt (a : ∀ m, Site m → Bit) (δ : ℝ) (m : ℕ) :=
  Nat.findGreatest (possible a δ m) (m.choose 3)

variable {δ : ℝ}

theorem fixed_le (a : ∀ m, Site m → Bit) (hd : 0 ≤ δ) (m : ℕ) :
    fixedOpt a δ m ≤ dOpt a δ m := by
  by_cases hs : ∃ d, d ≤ m.choose 3 ∧ possible a δ m d
  · obtain ⟨d,hd',hp⟩ := hs
    obtain ⟨s,_,hc,he⟩ := Nat.findGreatest_spec (P := possible a δ m) hd' hp
    exact (feasible_iff a m _ hd).mpr ⟨s,hc,he⟩
  · by_contra! h
    have hh : 0 < fixedOpt a δ m := lt_of_le_of_lt (Nat.zero_le _) h
    exact hs ⟨_,Nat.findGreatest_le (P:=possible a δ m) _,
      Nat.findGreatest_of_ne_zero (P:=possible a δ m) (n:=m.choose 3) rfl hh.ne'⟩

theorem fixed_window (hd : 0 < δ) (hlt : δ < Variation.deltaQuarter Target.law) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ a : ∀ m, Site m → Bit,
      lower (h m) C ≤ fixedOpt a δ m ∧ fixedOpt a δ m ≤ dOpt a δ m ∧
        dOpt a δ m < upper (h m) C := by
  obtain ⟨c,hc,hf⟩ := Block.achieve hd
  obtain ⟨b,_,hw⟩ := full_window hd hlt
  let C := max c b
  refine ⟨C,hc.trans (le_max_left _ _),?_⟩
  filter_upwards [hf C (le_max_left _ _),hw C (le_max_right _ _)] with m hm hu
  intro a
  obtain ⟨Ω,inst,μ,t,hμ,hn,ht,hb,hfixed,he⟩ := hm (a m)
  let s : Sampler m := ⟨Ω,inst,μ,t,hμ,hn,ht⟩
  have hp : Fixed s := by
    intro r
    obtain ⟨J,f,_,ht'⟩ := hfixed r
    exact ⟨Face.known J,f,ht'⟩
  have hs : lower (h m) C + reads m s ≤ m.choose 3 := (cost_iff s).mpr hb
  exact ⟨Nat.le_findGreatest (P:=possible a δ m) (Nat.le_of_add_right_le hs) ⟨s,hp,hs,he⟩,
    fixed_le a hd.le m,(hu a).2⟩

theorem fixed_threshold (hd : 0 < δ) (hlt : δ < Variation.deltaQuarter Target.law)
    (a : ∀ m, Site m → Bit) :
    ((fun m => (fixedOpt a δ m : ℝ) - H m ^ 3 / 6) =O[atTop] (fun m => h m ^ 2)) ∧
    ((fun m => (fixedOpt a δ m : ℝ) - (h m ^ 3 / 6 + h m ^ 2 * Real.logb 2 (h m) / 2))
      =O[atTop] (fun m => h m ^ 2)) := by
  obtain ⟨C,hC,hw⟩ := fixed_window hd hlt
  have hb : ∀ᶠ m : ℕ in atTop, |(fixedOpt a δ m : ℝ) - H m ^ 3 / 6| ≤
      (9 / 2 * (C + 3)) * h m ^ 2 := by
    filter_upwards [hw,h_tendsto.eventually_ge_atTop 16,h_tendsto.eventually_ge_atTop (C+3)]
      with m hm hh hc
    obtain ⟨hl,hle,hu⟩ := hm a
    exact rounded_window hh hC hc (Nat.cast_le.mpr hl) (Nat.cast_le.mpr (hle.trans hu.le))
  constructor
  · apply IsBigO.of_bound (9 / 2 * (C + 3))
    filter_upwards [hb] with m hm
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h m))] using hm
  · apply IsBigO.of_bound (9 / 2 * (C + 3) + 11)
    filter_upwards [hb,h_tendsto.eventually_ge_atTop 16] with m hm hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h m)),add_mul]
    exact (abs_sub_le _ (H m ^ 3 / 6) _).trans (add_le_add hm (cubic_expansion hh))

end GP.Sharp
