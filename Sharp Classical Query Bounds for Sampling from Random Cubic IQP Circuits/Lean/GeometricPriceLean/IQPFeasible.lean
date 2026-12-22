import GeometricPriceLean.IQPAttain

/-! The rounded optimal budget equals the largest achievable number of
guaranteed omissions, including the boundary case of exact sampling. -/

noncomputable section
namespace GP.Sharp
open GP.Cubic GP.Paths GP.Adaptive Finset
open scoped Classical BigOperators

theorem full_access (a : ∀ m, Site m → Bit) (m : ℕ) :
    ∃ s : Sampler m, 0 + reads m s ≤ m.choose 3 ∧ err a m s = 0 := by
  let t := Guess.read (univ : Finset (Triple m)).toList
  let s : Sampler m := ⟨Guess.Table m,inferInstance,Guess.tableMass (a m),t,
    fun f => prod_nonneg (fun X _ => (Single.normalized (a m) X).1 (f X)),
    Guess.table_total (a m),fun f => Realize.read_coordinates _ _⟩
  refine ⟨s,(cost_iff s).mpr ?_,?_⟩
  · intro f X
    change (Greedy.seen (Guess.read univ.toList f) X).card + 0 ≤ m.choose 3
    rw [Realize.read_seen, add_zero,card_univ,triple_card]
  · have hlaw : Lower.law (Guess.tableMass (a m)) t = Single.law (a m) := by
      funext X y
      have ho (f : Guess.Table m) : (t f).output X = f X := by
        rw [show t = Guess.read univ.toList from rfl, Guess.read_output]
        simp
      rw [Lower.law]
      simp_rw [ho]
      exact Guess.table_marginal _ _ _
    change (𝔼 X, Cells.tv (Single.law (a m) X) (Lower.law (Guess.tableMass (a m)) t X)) = 0
    rw [hlaw]
    simp [Cells.tv]

private theorem to_best {a : ∀ m, Site m → Bit} {m d : ℕ} {s : Sampler m}
    (hs : d + reads m s ≤ m.choose 3) : best a m d ≤ err a m s := by
  have hb : BddBelow (Threshold.eligibleErrors reads (err a) m d) := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,_,rfl⟩
    exact error_nonneg (a m) f
  exact csInf_le hb ⟨s,hs,rfl⟩

/-- The optimum is a genuine inclusive threshold, without any
positive slack in the error tolerance. -/
theorem feasible_iff (a : ∀ m, Site m → Bit) (m d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    d ≤ dOpt a δ m ↔ ∃ s : Sampler m, d + reads m s ≤ m.choose 3 ∧ err a m s ≤ δ := by
  constructor
  · intro hd
    have hcap : dOpt a δ m ≤ m.choose 3 :=
      Nat.findGreatest_le (P := fun k => best a m k ≤ δ) _
    obtain ⟨f,hf,he⟩ := full_access a m
    have hzero : best a m 0 ≤ δ := (to_best hf).trans (he.le.trans hδ)
    have hopt : best a m (dOpt a δ m) ≤ δ :=
      Nat.findGreatest_spec (P := fun k => best a m k ≤ δ) (Nat.zero_le _) hzero
    obtain ⟨s,hs,herr⟩ := attain a m _ hcap
    exact ⟨s,(Nat.add_le_add_right hd _).trans hs,herr.le.trans hopt⟩
  · rintro ⟨s,hs,he⟩
    exact Nat.le_findGreatest (P := fun k => best a m k ≤ δ)
      (Nat.le_of_add_right_le hs) ((to_best hs).trans he)

end GP.Sharp
