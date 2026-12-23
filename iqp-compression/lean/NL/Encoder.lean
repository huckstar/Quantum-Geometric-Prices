import NL.Spectral
import NL.ListBound

/-!
Fixed-length, deterministic preprocessing with an arbitrary decoder.
All densities are relative to uniform output measure. No positivity or
normalization of decoder centers is needed for this lower bound.
-/
open Finset
namespace GP.Nonlinear
noncomputable section
variable {X Y Z H : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype H]

def densityTV (P Q : Y → ℝ) : ℝ := uavg (fun y => |P y - Q y|) / 2

theorem close_pair {P Q R : Y → ℝ}
    (hP : densityTV P R ≤ 1/50) (hQ : densityTV Q R ≤ 1/50) :
    uavg (fun i => |P i - Q i|) ≤ 2/25 := by
  have h := uavg_mono (f := fun i => |P i - Q i|)
    (g := fun i => |P i - R i| + |Q i - R i|) (fun i => by
      dsimp only
      rw [abs_sub_comm (Q i) (R i)]
      exact abs_sub_le _ _ _)
  rw [uavg_add] at h
  unfold densityTV at hP hQ
  linarith

theorem count_accurate [Nonempty X] (err : X → ℝ) (he : ∀ x, 0 ≤ err x)
    (hmean : uavg err ≤ 1/100)
    (G : Finset X) (hG : 4 * Fintype.card X ≤ 5 * G.card) :
    3 * Fintype.card X ≤ 10 * (G.filter (fun x => err x ≤ 1/50)).card := by
  classical
  let A := G.filter (fun x => err x ≤ 1/50)
  have hv : (1:ℝ)/50 * (↑(G \ A).card : ℝ) ≤ ∑ x, err x := by
    calc
      _ = ∑ _x ∈ G \ A, (1:ℝ)/50 := by simp [mul_comm]
      _ ≤ ∑ x ∈ G \ A, err x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hg, hn⟩ := mem_sdiff.mp hx
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hg,h⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => he i
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold uavg at hmean
  have m := (div_le_iff₀ hp).mp hmean
  have j : 2 * (G \ A).card ≤ Fintype.card X := by
    have l : (2:ℝ) * ↑(G \ A).card ≤ ↑(Fintype.card X) := by linarith
    exact_mod_cast l
  have hcard := card_sdiff_add_card_eq_card (show A ⊆ G from filter_subset _ _)
  change 3 * Fintype.card X ≤ 10 * A.card
  omega

omit [Fintype X] in
theorem count_by_message (s : Finset X) (code : X → Z) {L : ℕ}
    (h : ∀ t : Finset X, t ⊆ s → (∀ x ∈ t, ∀ y ∈ t, code x = code y) → t.card ≤ L) :
    s.card ≤ Fintype.card Z * L := by
  classical
  have H' : Set.MapsTo code (↑s : Set X) (↑(univ : Finset Z) : Set Z) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise H']
  calc
    _ ≤ ∑ _z : Z, L := by
      refine sum_le_sum fun z _ => h _ (filter_subset _ _) ?_
      intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    _ = _ := by simp

/-- Any encoder needs enough distinct words to cover the retained input set. -/
theorem price_from_slices [Nonempty X] {n p N k B : ℕ}
    (W : X → Y → ℝ) (code : X → Z) (centers : Z → Y → ℝ)
    (side : X → H) (T : X → CDir n →ₗ[ZMod 2] CMat n)
    (hinj : ∀ {x y}, side x = side y → T x = T y → x = y)
    (hx : Fintype.card X = 2^N) (hz : Fintype.card Z ≤ 2^k)
    (hb : Fintype.card H ≤ 2^B)
    (G : Finset X) (hG : 4 * Fintype.card X ≤ 5 * G.card)
    (hs : ∀ x ∈ G, ∀ y ∈ G, side x = side y →
      uavg (fun i => |W x i - W y i|) ≤ 2/25 →
      ∃ A : Finset (CDir n), 2^n ≤ 3000 * A.card ∧
        ∀ a ∈ A, ((T x - T y) a).rank < 100*p)
    (he : uavg (fun x => densityTV (W x) (centers (code x))) ≤ 1/100) :
    N ≤ k + B + (n^2 + 200*p*n^2 + 12*n + 12*n^2) + 2 := by
  classical
  let e := fun x => densityTV (W x) (centers (code x))
  have hn : ∀ x, 0 ≤ e x := by
    intro x
    unfold e densityTV uavg
    positivity
  let s := G.filter (fun x => e x ≤ 1/50)
  let l := n^2 + 200*p*n^2 + 12*n + 12*n^2
  have ha : 3 * Fintype.card X ≤ 10 * s.card := count_accurate e hn he G hG
  have hsize : s.card ≤ Fintype.card (Z × H) * 2^l := by
    refine count_by_message s (fun x => (code x,side x)) ?_
    intro t ht hm
    apply tensor_list_bound t T
    · exact fun x hxt y hyt eT => hinj (congrArg Prod.snd (hm x hxt y hyt)) eT
    · intro x hxt y hyt
      obtain ⟨hxg,hxe⟩ := mem_filter.mp (ht hxt)
      obtain ⟨hyg,hye⟩ := mem_filter.mp (ht hyt)
      have heq : code x = code y := congrArg Prod.fst (hm x hxt y hyt)
      apply hs x hxg y hyg (congrArg Prod.snd (hm x hxt y hyt))
      unfold e at hxe hye
      rw [heq] at hxe
      exact close_pair hxe hye
  rw [Fintype.card_prod] at hsize
  rw [hx] at ha
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  change 2^N ≤ 2^(k+B+l+2)
  rw [pow_add, pow_add, pow_add]
  have hl := hsize.trans (Nat.mul_le_mul_right (2^l) (Nat.mul_le_mul hz hb))
  omega

end
end GP.Nonlinear
