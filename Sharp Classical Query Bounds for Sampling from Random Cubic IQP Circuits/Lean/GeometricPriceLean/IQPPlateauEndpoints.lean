import GeometricPriceLean.IQPPlateauResult

/-! The interval of the first plateau is eventually nonempty, so its
uniform convergence gives unconditional limits at both endpoints. -/

noncomputable section
namespace GP.Sharp
open GP.Cubic GP.Paths GP.Threshold Filter

theorem plateau_nonempty : ∀ᶠ m : ℕ in atTop, dPlus m ≤ m-2 := by
  have hlog := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp h_tendsto
  filter_upwards [ListRate.row_exponent 125, h_tendsto.eventually_ge_atTop 16,
    hlog.eventually_ge_atTop 16, eventually_ge_atTop 3] with m hrow hh hl hm
  change 125 * h m ^ 3 ≤ Real.log m / 400 at hrow
  change 16 ≤ Real.logb 2 (h m) at hl
  obtain ⟨hn,hb,_⟩ := log_correction hh
  obtain ⟨hn',hb',_⟩ := log_correction hl
  let x := h m + Real.logb 2 (h m) + 2*margin m
  have hx : 0 ≤ x := by unfold x margin; linarith only [hh,hn,hn']
  have hu : (⌈x⌉₊ : ℝ) ≤ 5*h m := by
    have hc := Nat.ceil_lt_add_one hx
    unfold x margin at hc ⊢
    linarith only [hc,hh,hb,hb']
  have hd : (dPlus m : ℝ) ≤ (5*h m)^3 := by
    calc
      _ ≤ ((⌈x⌉₊ : ℕ) : ℝ)^3 := by
        rw [← Nat.cast_pow]
        exact Nat.cast_le.mpr (Nat.choose_le_pow _ _)
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hs : (dPlus m : ℝ) + 2 ≤ m := by
    linarith only [hd,hrow,hm',Real.log_le_self (Nat.cast_nonneg m)]
  exact Nat.le_sub_of_add_le (by exact_mod_cast hs)

theorem plateau_left (a : ∀ m, Site m → Bit) :
    Tendsto (fun m => best a m (dPlus m)) atTop (nhds (Variation.deltaQuarter Target.law)) :=
  limit_quarter a dPlus (plateau_nonempty.mono fun _ h => ⟨le_rfl,h⟩)

theorem plateau_right (a : ∀ m, Site m → Bit) :
    Tendsto (fun m => best a m (m-2)) atTop (nhds (Variation.deltaQuarter Target.law)) :=
  limit_quarter a (fun m => m-2) (plateau_nonempty.mono fun _ h => ⟨h,le_rfl⟩)

end GP.Sharp
