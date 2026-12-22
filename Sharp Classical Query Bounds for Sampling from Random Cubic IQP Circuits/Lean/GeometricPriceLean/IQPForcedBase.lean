import GeometricPriceLean.IQPFiberSupport

/-! Counting activation events and expressing small-fiber mass as a uniform mean. -/
noncomputable section
namespace GP.Forced
open GP.Cubic GP.Paths GP.FiberRows Finset
open scoped Classical BigOperators
variable {m : ℕ}

def verts (H : Finset (Triple m)) := H.biUnion Subtype.val

def On (S : Finset (Fin m)) (x : Site m) := ∀ j ∈ S, x j = 1

def lit (S : Finset (Fin m)) (x : Site m) : ℝ := if On S x then 1 else 0

theorem lit_nonneg (S : Finset (Fin m)) (x : Site m) : 0 ≤ lit S x := by
  unfold lit
  split <;> norm_num

theorem lit_mul (S T : Finset (Fin m)) (x : Site m) :
    lit S x * lit T x = lit (S ∪ T) x := by
  have h : On (S ∪ T) x ↔ On S x ∧ On T x := by simp [On]; exact ⟨fun h => ⟨fun j hj => h _ (.inl hj),fun j hj => h _ (.inr hj)⟩, fun h j hj => hj.elim (h.1 _) (h.2 _)⟩
  unfold lit
  rw [h]
  split_ifs <;> simp_all

theorem lit_mean (S : Finset (Fin m)) :
    (𝔼 x, lit S x) = 1 / (2 : ℝ) ^ S.card := by
  let W := univ.filter (On S)
  let f (x : W) : (Sᶜ : Finset (Fin m)) → Bit := fun j => x.val j.val
  have hb : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      funext j
      by_cases h : j ∈ S
      · exact ((mem_filter.mp x.property).2 j h).trans ((mem_filter.mp y.property).2 j h).symm
      · exact congrFun he ⟨j,mem_compl.mpr h⟩
    · intro u
      let x : Site m := fun j => if h : j ∈ Sᶜ then u ⟨j,h⟩ else 1
      have hx : x ∈ W := mem_filter.mpr ⟨mem_univ _,fun j hj =>
        dif_neg (show j ∉ Sᶜ from fun h => mem_compl.mp h hj)⟩
      exact ⟨⟨x,hx⟩, funext fun j => dif_pos j.property⟩
  have h := Fintype.card_congr (Equiv.ofBijective f hb)
  rw [Fintype.card_coe, assignment_card] at h
  have hcard : W.card * 2 ^ S.card = Fintype.card (Site m) := by
    rw [h, ← pow_add, card_compl, site_card, Nat.sub_add_cancel (card_le_univ _),
      Fintype.card_fin]
  unfold lit
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_eq_div_iff (by positivity) (by positivity),
    one_mul]
  exact_mod_cast hcard

def good (H : Finset (Triple m)) (b : ℕ) (x : Site m) : ℝ :=
  if p (coordinate H) (index (coordinate H) x) ≤ 1/(2:ℝ)^b then 1 else 0

theorem good_nonneg (H : Finset (Triple m)) (b : ℕ) (x : Site m) : 0 ≤ good H b x := by
  unfold good
  split <;> norm_num

theorem good_mean (H : Finset (Triple m)) (b : ℕ) :
    (𝔼 x, good H b x) = ∑ i : Option (Index (coordinate H)),
      if p (coordinate H) i ≤ 1/(2:ℝ)^b then p (coordinate H) i else 0 := by
  rw [Fintype.expect_eq_sum_div_card, ← sum_fiberwise univ (index (coordinate H)) (good H b),
    sum_div]
  refine sum_congr rfl fun i _ => ?_
  have eq : ∑ x ∈ fiber (coordinate H) i, good H b x =
      ∑ _x ∈ fiber (coordinate H) i, if p (coordinate H) i ≤ 1/(2:ℝ)^b then (1:ℝ) else 0 := by
    refine sum_congr rfl fun x hx => ?_
    rw [good, (mem_filter.mp hx).2]
  unfold fiber at eq
  rw [eq]
  split <;> simp [p, fiber]

theorem good_one {H : Finset (Triple m)} {b : ℕ} {x : Site m}
    {S : Finset (Fin m)} (hb : b ≤ S.card)
    (hf : ∀ y : Site m, (∀ e ∈ H, cube y e = cube x e) → ∀ j ∈ S, y j = x j) :
    good H b x = 1 := by
  refine if_pos ((forced_mass (coordinate H) S (index (coordinate H) x)
    (fun y hy z hz j hj => (hf y ((coordinate_fiber H y x).mp hy) j hj).trans
      (hf z ((coordinate_fiber H z x).mp hz) j hj).symm)).trans ?_)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hb)

theorem on_active {e : Triple m} {x : Site m} (h : On e.val x) : cube x e ≠ 0 :=
  (prod_eq_one h).trans_ne one_ne_zero

end GP.Forced
