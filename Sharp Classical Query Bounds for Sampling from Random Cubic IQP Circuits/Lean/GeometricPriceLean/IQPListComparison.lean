import GeometricPriceLean.IQPListTail
import GeometricPriceLean.IQPListRate
import GeometricPriceLean.IQPFiberSupport
import GeometricPriceLean.IQPClipBound

/-!
# Lemma 9. Simultaneous comparison over admissible lists
The shift set is a genuine subspace of the coefficient space. The bound
is uniform over lists, outputs and public signs once the list size, coordinate
support and maximum mass of nonzero fibers obey the given bounds.
-/
noncomputable section
namespace GP.ListTest
open GP.Cubic GP.Paths GP.FiberRows GP.ListRate GP.Comparison Finset Filter
open scoped Classical BigOperators

abbrev Space (m : ℕ) := Submodule Bit (Tape m)
variable {m : ℕ} (a : Site m → Bit) (y : Site m) (U : Space m)
    {f : ℝ → ℝ} {η L : ℝ}

def center (X : Tape m) := Real.sqrt (p U none) * coord a y U X none

def gap (f : ℝ → ℝ) (X : Tape m) :=
  (𝔼 u : U, f (Single.amp a (X+u.val) y)) -
    Pisier.K (1 - p U none) f (center a y U X)

theorem gap_eq (X : Tape m) : gap a y U f X =
    Pisier.discrepancy (ξ U) (fun i => p U (some i)) (p U none) f (coord a y U X) := by
  simp only [gap, decompose, center, Pisier.discrepancy, Pisier.average, nonzero_sum]

theorem invariant (X : Tape m) (u : U) : gap a y U f (X+u.val) = gap a y U f X := by
  unfold gap center
  rw [coord_invariant]
  have h : (𝔼 v : U, f (Single.amp a (X+u.val+v.val) y)) =
      𝔼 v : U, f (Single.amp a (X+v.val) y) :=
    Fintype.expect_equiv (Equiv.addLeft u) _ _ (by intro v; simp [add_assoc])
  rw [h]

def small (C : ℝ) (U : Space m) : Prop :=
  (∃ S, Supported U S ∧ (2:ℝ)^S.card ≤ D C m) ∧ (∀ i, p U (some i) ≤ B m)

theorem one (C : ℝ) (hη : 0 < η) (hL : 0 < L)
    (hf : ∀ x y, |f x-f y| ≤ L*|x-y|) (hb : ∀ x, |f x| ≤ 1)
    (hu : 64 ≤ size m) (hd : D C m ≤ size m) (hp : D C m ≤ (2:ℝ)^(size m ^ 10))
    (hs : 4 * (2 * L * D C m) / Real.sqrt (size m) ≤ η / 2)
    (hB : 0 < B m) (ha : small C U) :
    (𝔼 X, if |gap a y U f X| < η then (0:ℝ) else 1) ≤ cost (size m) (B m) L η := by
  obtain ⟨⟨S, hS, hcard⟩, hmax⟩ := ha
  obtain ⟨hD,hmin⟩ := support_bounds U S hS hcard hp
  have hm : size m ^ 100 = (m:ℝ) := by rw [size_power]; norm_num
  have htail := one_tail hu hm (hD.trans hd)
    (show 4 * (2 * L * Fintype.card (Option (Index U))) / Real.sqrt (size m) ≤ η/2 from
      le_trans (by gcongr) hs)
    (b a y U) (orthonormal a y U) (fun i => flat a y U _ i (hmin i))
    (ξ_injective U) (p_pos U none).le (p_le_one U none)
    (fun i => (p_pos U (some i)).le) (fun i => p_le_one U (some i))
    hB hmax hL hf hb hη
  refine Eq.trans_le ?_ htail
  apply expect_congr rfl
  intro X _
  rw [gap_eq]
  unfold coord
  split <;> split <;> first | rfl | order

variable {I : Type} [Fintype I]

def ok (a : Site m → Bit) (f : ℝ → ℝ) (η : ℝ) (V : I → Space m)
    (i : I) (X : Tape m) (y : Site m) : Prop := |gap a y (V i) f X| < η

def admissible (C : ℝ) (V : I → Space m) : Prop :=
  (Fintype.card I:ℝ) ≤ ListRate.count C m ∧ ∀ i, small C (V i)

/-- The uniform o(1) estimate, stated with an arbitrary failure tolerance.
It even holds after the output label is fixed in advance. -/
theorem simultaneous (C : ℝ) (hη : 0 < η) (hL : 0 < L)
    (hf : ∀ x y, |f x-f y| ≤ L*|x-y|) (hb : ∀ x, |f x| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : Site m → Bit) (I : Type) [Fintype I] (V : I → Space m),
      admissible C V → ∀ y, (𝔼 X, Lower.miss (ok a f η V) X y) ≤ δ := by
  filter_upwards [size_grows.eventually (eventually_ge_atTop 64), D_le_size C, D_le_power C,
    smoothing C hη hL, B_pos, (decay C hη hL).eventually (gt_mem_nhds hδ)]
    with m hu hd hp hs hB hdecay
  intro a I _ V ha y
  have h := list_miss (fun i X => ok a f η V i X y)
    (fun i => one a y (V i) C hη hL hf hb hu hd hp hs hB (ha.2 i))
  have h' := h.trans ((mul_le_mul_of_nonneg_right ha.1 (show 0 ≤ cost (size m) (B m) L η by
    unfold cost; positivity)).trans (le_of_lt hdecay))
  refine Eq.trans_le ?_ h'
  apply expect_congr rfl
  intro X _
  simp only [Lower.miss]
  split <;> rfl

end GP.ListTest
