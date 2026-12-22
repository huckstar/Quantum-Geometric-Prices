import GeometricPriceLean.IQPBlockMoments
import GeometricPriceLean.IQPBlockRate
import GeometricPriceLean.IQPMixtureTV
import GeometricPriceLean.IQPRealize

/-! An input-independent choice of blocks and component, followed by
coordinate queries, attains fixed accuracy with a constant offset in width. -/
noncomputable section
namespace GP.Block
open GP.Cubic GP.Paths GP.Adaptive GP.Face Finset Filter Real
open scoped Classical BigOperators NNReal

theorem loss_zero : Tendsto loss atTop (nhds 0) := by
  have h₁ := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h₂ : Tendsto (fun u : ℝ => exp (-(u^6))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (by decide : 6 ≠ 0)))
  have h := ((h₁.add (h₂.const_mul 3)).sqrt).add (((h₁.const_mul (exp 1)).add
    (h₂.const_mul 4)).sqrt)
  unfold loss
  simpa only [div_eq_mul_inv,one_mul,mul_zero,add_zero,sqrt_zero] using h

theorem achieve {δ : ℝ} (hd : 0 < δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ᶠ m : ℕ in atTop,
    ∀ a : Site m → Bit, ∃ (Ω : Type) (_inst : Fintype Ω) (μ : Ω → ℝ)
      (t : Ω → Strategy Bit (Tape m) (Site m)),
      (∀ r, 0 ≤ μ r) ∧ (∑ r, μ r = 1) ∧ (∀ r, Greedy.Coordinates (t r)) ∧
      (∀ r X, (Greedy.seen (t r) X).card + Threshold.lower (Threshold.h m) C ≤ m.choose 3) ∧
      (∀ r, ∃ (J : Finset (Fin m)) (f : Guess.Table m), J.card = ⌊Threshold.H m - C⌋₊ ∧
        t r = Guess.read (Face.known J).toList f) ∧
      (𝔼 X, Cells.tv (Single.law a X) (Lower.law μ t X)) ≤ δ := by
  obtain ⟨n,w,c,v,hv,hw,hn,ht⟩ := Mixture.tv hd
  let A := (1:ℝ) + ∑ i, scale (c i) v
  have hpos (i : Fin n) (_ : i ∈ univ) : 0 ≤ scale (c i) v := zero_le_one.trans (scale_ge _ _)
  have hA : 1 ≤ A := le_add_of_nonneg_right (sum_nonneg hpos)
  have hle (i : Fin n) : scale (c i) v ≤ A := (single_le_sum hpos (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C₀,h₀,hr⟩ := rate A hA
  refine ⟨C₀,h₀,?_⟩
  intro C hC
  have hvp : 0 < (v:ℝ)/2 := half_pos (NNReal.coe_pos.mpr hv)
  filter_upwards [hr C hC,ht, Comparison.size_grows.eventually_ge_atTop 64,
    Comparison.size_grows.eventually_ge_atTop (log A),
    Comparison.size_grows.eventually_ge_atTop (1/((v:ℝ)/2)),
    (loss_zero.comp Comparison.size_grows).eventually (gt_mem_nhds (half_pos hd))]
    with m hrat htv hu hlog hvu hδ
  intro a
  let k := ⌊Threshold.H m - C⌋₊
  let u := Comparison.size m
  let d := ⌈u^3⌉₊
  obtain ⟨hkp,hdp,hkd,hk,hd₀,ha⟩ := hrat
  haveI : NeZero d := ⟨hdp.ne'⟩
  obtain ⟨e⟩ : Nonempty ((Fin k × Fin d) ↪ Fin m) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (show k*d ≤ m from hkd)
  have hu' : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hnn : 1/u ≤ (v:ℝ)/2 := by
    rw [div_le_iff₀ hu',mul_comm]
    exact (div_le_iff₀ hvp).mp hvu
  have hm : u^100 = m := by unfold u; rw [Comparison.size_power]; norm_num
  let g := fun i => weight a e (c i) v
  have hg (i j X y) : 0 < g i j X y := wt_pos _ _ _ _ _
  obtain ⟨Ω,inst,μ,t,hμ,h1,hc,hb,hfixed,he⟩ := Realize.build (block e) (card e) g hg
    (fun i j X y => wt_known (c i) v a (block e j) X y) w hw hn
  refine ⟨Ω,inst,μ,t,hμ,h1,hc,hb,?_,?_⟩
  · intro r
    obtain ⟨j,f,hf⟩ := hfixed r
    exact ⟨block e j,f,card e j,hf⟩
  rw [he]
  apply htv a (fun i => Masks.law (g i))
    (fun i X => (Masks.law_probability (g i) (hg i) X).2)
    (fun i X y => ((Masks.law_probability (g i) (hg i) X).1 y).le)
  intro i
  have hl := Real.log_le_log (zero_lt_one.trans_le (scale_ge _ _)) (hle i)
  exact (approximation a e (c i) v u hu hm hd₀ hnn (hl.trans hlog) hk (Nat.le_ceil _) hkd
    hkp ((mul_le_mul_of_nonneg_left hl (by positivity)).trans ha)).trans
      (le_of_lt hδ)

end GP.Block
