import GeometricPriceLean.IQPDesignBound
import GeometricPriceLean.IQPDesignRate
import GeometricPriceLean.IQPListLower

/-! Transfer a one-sided Gaussian estimate on any designated collection
of light fibers to an adaptive test on the actual coefficient tape. -/

noncomputable section
namespace GP.Design
open GP.Cubic GP.Paths GP.FiberRows GP.Adaptive GP.ListTest GP.ListRate
open GP.Comparison MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical BigOperators

variable {m : ℕ} (a : Site m → Bit) (y : Site m) (U : Space m)
    {f : ℝ → ℝ} {η L K R B : ℝ}

theorem score_eq (f : ℝ → ℝ) (X : Tape m) :
    score (key U) (p U) f (coord a y U X) =
    𝔼 u : U, f (Single.amp a (X+u.val) y) := by
  apply expect_congr rfl
  intro u _
  rw [reconstruct a y U]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [coord_translate, Pisier.coeffs]
  ring

theorem one (hη : 0 < η) (hL : 0 < L)
    (hf : ∀ x y, |f x-f y| ≤ L*|x-y|) (hg : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hu : 64 ≤ size m) (hd : D K m ≤ size m) (hp : D K m ≤ (2:ℝ)^(size m ^ 10))
    (hs : 4 * (2 * L * D K m) / Real.sqrt (size m) ≤ η / 2)
    (hB : 0 < B) (ha : ∃ S, Supported U S ∧ (2:ℝ)^S.card ≤ D K m)
    (hR : ∀ c, Pisier.K (∑ i, light (p U) B i) f c ≤ R) :
    (𝔼 X, if (𝔼 u : U, f (Single.amp a (X+u.val) y)) < R + η then (0:ℝ) else 1)
      ≤ cost (size m) B L η := by
  obtain ⟨S,hS,hcard⟩ := ha
  obtain ⟨hD,hmin⟩ := support_bounds U S hS hcard hp
  have hm : size m ^ 100 = (m:ℝ) := by rw [size_power]; norm_num
  let F := score (key U) (p U) f
  let A := 2 * L * Fintype.card (Option (Index U))
  have hA : 0 ≤ A := by unfold A; positivity
  have hsm : 4*A/Real.sqrt (size m) ≤ η/2 := le_trans (by unfold A; gcongr) hs
  have hlip : ∀ x y, |F x - F y| ≤ A * ‖x-y‖ :=
    score_sup (key U) (fun i => (p_pos U i).le) (p_le_one U) hL hf
  have hc : LipschitzWith ⟨A,hA⟩ F := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hlip
  have h := desmooth (size m) hu hm (hD.trans hd) (b a y U) (FiberRows.norm a y U)
    (fun i => flat a y U _ i (hmin i)) F hc.continuous.measurable A hA hlip (R+η/2)
  rw [Reference.law_of_orthonormal (b a y U) (orthonormal a y U)] at h
  have ht := score_tail (key_injective U) (fun i => (p_pos U i).le) hB hL hf hg hR (half_pos hη)
  have hh := h.trans (add_le_add ht le_rfl)
  rw [PhaseLaw.mass (b a y U) _ (measurableSet_le measurable_const hc.continuous.measurable.abs)] at hh
  refine le_trans ?_ hh
  apply Finset.expect_le_expect
  intro X _
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
  change _ ≤ if R + η/2 + 4*A/Real.sqrt (size m) ≤ |F (coord a y U X)| then (1:ℝ) else 0
  unfold F
  rw [score_eq]
  split
  · split <;> norm_num
  · rename_i hfail
    rw [if_pos ((show R + η/2 + 4*A/Real.sqrt (size m) ≤ R+η by linarith only [hsm]).trans
      ((le_of_not_gt hfail).trans (le_abs_self _)))]

variable {I : Type}

def passes (a : Site m → Bit) (f : ℝ → ℝ) (r : ℝ) (V : I → Space m)
    (i : I) (X : Tape m) (y : Site m) : Prop :=
      (𝔼 u : V i, f (Single.amp a (X+u.val) y)) < r

theorem accepted (V : I → Space m) (hR : 0 ≤ R) (hg : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Lower.Comparison (fun X y => f (Single.amp a X y)) (passes a f R V) (shifts V) R := by
  refine ⟨fun _ _ => hg _,hR,?_,?_,?_⟩
  · intro i
    exact ⟨0,(mem_shifts V i 0).mpr (V i).zero_mem⟩
  · intro i X y d hd
    let u : V i := ⟨d,(mem_shifts V i d).mp hd⟩
    have h : (𝔼 v : V i, f (Single.amp a (X+d+v.val) y)) =
      𝔼 v : V i, f (Single.amp a (X+v.val) y) :=
      Fintype.expect_equiv (Equiv.addLeft u) _ _ (by intro v; simp [u,add_assoc])
    rw [passes,passes,h]
  · intro i X y ho
    unfold passes at ho
    have hm := ho.le
    rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)] at hm
    rw [shifts,sum_map,sum_const,card_map,card_univ,nsmul_eq_mul,mul_comm]
    exact hm

end GP.Design
