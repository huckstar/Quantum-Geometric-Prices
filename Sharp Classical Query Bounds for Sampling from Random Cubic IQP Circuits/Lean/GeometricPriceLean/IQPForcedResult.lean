import GeometricPriceLean.IQPDenseLoss

/-!
# Small fibers of an unrestricted family of triples

This is the case r = s = 0 of Lemma 10. For each positive tolerance
both constants are independent of b and m. The dense case uses the
original family. When there are many vertices, a linear number of
selected edges suffices.
-/
noncomputable section
namespace GP.Forced
open GP.Cubic GP.Paths GP.FiberRows Finset Filter
open scoped Classical BigOperators
variable {m b K C : ℕ} (H : Finset (Triple m))

theorem dense_point (hc : b.choose 3 + C*b^2 ≤ H.card) (x : Site m) :
    (C:ℝ)*b^2 ≤ 25 * charge H x + (C:ℝ)*b^2 * good H b x := by
  by_cases hb : b ≤ (fixed H x).card
  · rw [good_one hb (fixed_bit H x), mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (charge_nonneg H x))
  · have h₁ := hc.trans (fixed_count H x)
    have h₂ := Nat.choose_le_choose 3 (not_le.mp hb).le
    have h₃ : C*b^2 ≤ (touched H (missing H x)).card := by omega
    have h₄ : (C:ℝ)*b^2 ≤ (touched H (missing H x)).card := by exact_mod_cast h₃
    exact (h₄.trans (missing_loss H x)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (good_nonneg _ _ _)))

theorem dense (hk : 0 < K) (hb : 1 ≤ b) (hs : (verts H).card ≤ K*b)
    (hc : b.choose 3 + (1600*K^2)*b^2 ≤ H.card) :
    1/2 ≤ 𝔼 x, good H b x := by
  have h := expect_le_expect (s:=univ) (fun x _ => dense_point H hc x)
  rw [Fintype.expect_const,expect_add_distrib,← mul_expect,← mul_expect] at h
  have hl : ((verts H).card:ℝ)^2 ≤ ((K:ℝ)*b)^2 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) _
  push_cast at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1600*K^2*b^2 by positivity)
  linarith only [charge_mean H, hl, h]

/-- At fixed positive accuracy a single choice of K and C works for
every b ≥ 1, independently of the size of the ambient coordinate set. -/
theorem small {ε : ℝ} (he : 0 < ε) :
    ∃ K C : ℕ, 0 < K ∧ ∀ᶠ b : ℕ in atTop, ∀ (m : ℕ) (H : Finset (Triple m)),
    b.choose 3 + C*b^2 ≤ H.card → ∃ T ⊆ H, (T.biUnion Subtype.val).card ≤ K*b ∧
      1/4 - ε ≤ ∑ i : Option (Index (coordinate T)),
        if p (coordinate T) i ≤ 1/(2:ℝ)^b then p (coordinate T) i else 0 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (5/ε)
  have hL' : 0 < L := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 5/ε).trans hL)
  have hL'' : 5 ≤ ε*L := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hL).le
  let K := 3 * L
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,1600*K^2,hk,?_⟩
  filter_upwards [eventually_ge_atTop 1] with b hb
  intro m T hc
  rcases le_total (verts T).card (K*b) with h|h
  · refine ⟨T,Subset.rfl,h,?_⟩
    rw [← good_mean]
    exact le_trans (by linarith : (1:ℝ)/4 - ε ≤ 1/2) (dense T hk hb h hc)
  · obtain ⟨W,hw,hw',he'⟩ := sparse he hL'' hb h
    exact ⟨W,hw,hw', (good_mean W b) ▸ he'⟩

end GP.Forced
