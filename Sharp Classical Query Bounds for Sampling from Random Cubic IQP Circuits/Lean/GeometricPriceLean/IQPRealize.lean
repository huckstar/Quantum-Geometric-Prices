import GeometricPriceLean.IQPFaces
import GeometricPriceLean.IQPGreedy
import GeometricPriceLean.IQPReadAll
import GeometricPriceLean.IQPMasks

/-!
# A finite ensemble implementing the masked sampler

A seed fixes the mixture component and the mask, then selects an
input-independent output table from a product law. Querying the known
coefficients suffices to index this table because the weights are
unchanged by zero completion of the omitted coordinates.
-/

noncomputable section
namespace GP.Realize
open GP.Cubic GP.Paths GP.Adaptive Finset
open scoped BigOperators Classical
variable {m k n : ℕ}

theorem known_card (J : Finset (Fin m)) :
    (Face.known J).card + J.card.choose 3 = m.choose 3 := by
  let omitted := univ \ Face.known J
  have hm (e : Triple m) : e ∈ omitted ↔ e.val ⊆ J := by simp [omitted,Face.known]
  have he : omitted.card = (J.powersetCard 3).card := by
    apply card_bij (fun e _ => e.val)
    · exact fun e h => mem_powersetCard.mpr ⟨(hm e).mp h,e.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro s hs
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
      exact ⟨⟨s,hc⟩,(hm _).mpr hsub,rfl⟩
  rw [← Finset.card_powersetCard, ← he,add_comm]
  exact (card_sdiff_add_card_eq_card (subset_univ (Face.known J))).trans
    (card_univ.trans triple_card)

private theorem read_mem (l : List (Triple m)) (f : Guess.Table m) (X : Tape m)
    (φ : Module.Dual Bit (Tape m)) :
    φ ∈ Greedy.queries (Guess.read l f) X ↔ ∃ e ∈ l, φ = LinearMap.proj e := by
  induction l generalizing f with
  | nil => simp [Guess.read,Greedy.queries]
  | cons i is ih =>
    rw [Guess.read, Greedy.queries, List.mem_cons,ih]
    simp [or_and_right, exists_or]

theorem read_coordinates (l : List (Triple m)) (f : Guess.Table m) :
    Greedy.Coordinates (Guess.read l f) := by
  intro X φ h
  obtain ⟨e,_,he⟩ := (read_mem l f X φ).mp h
  exact ⟨e,he⟩

theorem read_seen (S : Finset (Triple m)) (f : Guess.Table m) (X : Tape m) :
    Greedy.seen (Guess.read S.toList f) X = S := by
  ext e
  rw [Greedy.mem_seen,read_mem]
  constructor
  · rintro ⟨d,hd,he⟩
    have h : e = d := by
      by_contra hn
      have hz := LinearMap.congr_fun he (Pi.single e 1)
      simp [Pi.single_eq_of_ne (Ne.symm hn)] at hz
    exact h.symm ▸ mem_toList.mp hd
  · intro he
    exact ⟨e,mem_toList.mpr he,rfl⟩

def tableMass (Q : Tape m → Site m → ℝ) (f : Guess.Table m) := ∏ X, Q X (f X)

theorem table_total {Q : Tape m → Site m → ℝ} (hQ : ∀ X, ∑ y, Q X y = 1) :
    ∑ f, tableMass Q f = 1 := by
  unfold tableMass
  rw [← Fintype.prod_sum Q]
  exact prod_eq_one fun X _ => hQ X

theorem table_marginal {Q : Tape m → Site m → ℝ} (hQ : ∀ X, ∑ y, Q X y = 1)
    (X : Tape m) (y : Site m) :
    (∑ f : Guess.Table m, tableMass Q f * (if f X = y then 1 else 0)) = Q X y := by
  let w := fun Z : Tape m => fun z : Site m =>
    Q Z z * (if X = Z then (if z = y then 1 else 0) else 1)
  have hw (f : Guess.Table m) :
      ∏ Z, w Z (f Z) = tableMass Q f * (if f X = y then 1 else 0) := by
    unfold w tableMass
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq X (fun Z => if f Z = y then (1:ℝ) else 0)]
  have hs (Z : Tape m) : ∑ z, w Z z = if X = Z then Q X y else 1 := by
    by_cases h : X = Z
    · simp [w,h,mul_ite]
    · simp [w,h,hQ]
  simp_rw [← hw]
  rw [← Fintype.prod_sum w]
  simp_rw [hs]
  exact Fintype.prod_ite_eq X (fun _ => Q X y)

variable {J : Type} [Fintype J] [Nonempty J]

theorem build (A : J → Finset (Fin m)) (ha : ∀ j, (A j).card = k)
    (g : Fin n → J → Tape m → Site m → ℝ) (hg : ∀ i j X y, 0 < g i j X y)
    (hknown : ∀ i j X y, g i j (Face.complete (A j) X) y = g i j X y)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    ∃ (Ω : Type) (_inst : Fintype Ω) (μ : Ω → ℝ)
      (t : Ω → Strategy Bit (Tape m) (Site m)),
      (∀ r, 0 ≤ μ r) ∧ (∑ r, μ r = 1) ∧ (∀ r, Greedy.Coordinates (t r)) ∧
      (∀ r X, (Greedy.seen (t r) X).card + k.choose 3 ≤ m.choose 3) ∧
      (∀ r, ∃ j f, t r = Guess.read (Face.known (A j)).toList f) ∧
      Lower.law μ t = Masks.mix w (fun i => Masks.law (g i)) := by
  let Q := fun i j X => Cells.normalize (g i j X)
  have hq (i j X) : ∑ y, Q i j X y = 1 := (Cells.normalize_probability (hg i j X)).2
  have hp (i j X y) : 0 < Q i j X y := (Cells.normalize_probability (hg i j X)).1 y
  have hc (i j X) : Q i j (Face.complete (A j) X) = Q i j X :=
    congrArg Cells.normalize (funext (hknown i j X))
  let Ω := Fin n × J × Guess.Table m
  let μ := fun r : Ω => w r.1 * ((Fintype.card J:ℝ)⁻¹ *
    tableMass (Q r.1 r.2.1) r.2.2)
  let t := fun r : Ω => Guess.read (Face.known (A r.2.1)).toList r.2.2
  refine ⟨Ω,inferInstance,μ,t,?_,?_,?_,?_,?_,?_⟩
  · intro r
    exact mul_nonneg (hw _) (mul_nonneg (by positivity)
      (prod_nonneg fun X _ => (hp _ _ X _).le))
  · have hj : (Fintype.card J:ℝ) ≠ 0 := by positivity
    unfold μ Ω
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,← Finset.mul_sum, table_total (hq _ _)]
    simp [hj,hn]
  · exact fun r => read_coordinates _ _
  · intro r X
    unfold t
    rw [read_seen, ← ha r.2.1, known_card]
  · exact fun r => ⟨r.2.1,r.2.2,rfl⟩
  · funext X y
    have ho (j : J) (f : Guess.Table m) :
        (Guess.read (Face.known (A j)).toList f).output X =
        f (Face.complete (A j) X) := by
      rw [Guess.read_output]
      apply congrArg f
      funext i
      by_cases hj : i ∈ Face.known (A j) <;> simp [Face.complete,hj]
    unfold Lower.law Masks.mix Masks.law μ t Ω
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,ho,mul_assoc,← Finset.mul_sum,
      table_marginal (hq _ _),hc,Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
    rfl

end GP.Realize
