import NL.SpectralLift
import NL.Score

/-! Mean fourth moment of the off-origin derivative and mean exceptional
mass for the control block. The entire zero-core slice is exceptional. -/
open LinearMap Module
open scoped BigOperators Classical
namespace GP.Nonlinear.SpectralCubic
noncomputable section
local notation "k" => ZMod 2
variable {n p : ℕ} {W : Type*} [AddCommGroup W] [Module k W]

lemma null_split [Finite W] (X : CInput n p) (s : AltForm.Split (CPoint n p) W) :
    (polar X s.v).nullSize = 2 * (obs s.v s.i X).nullSize := by
  have t : s.extract (polar X s.v) = (0, obs s.v s.i X) := by
    apply Prod.ext
    · change ((polar X s.v).form s.v).comp _ = 0
      rw [polar_ker, LinearMap.zero_comp]
    · rfl
  have r := s.pack_extract (polar X s.v)
  rw [t] at r
  rw [← r, s.nullSize_pack]

lemma alt_average (W : Type*) [AddCommGroup W] [Module k W] [Finite W] :
    uavg (fun A : AltForm W => (A.nullSize : ℝ)^2) ≤ 15 := by
  apply (div_le_iff₀ (show (0:ℝ) < Fintype.card (AltForm W) by exact_mod_cast Fintype.card_pos)).mpr
  have h := AltForm.second_moment W
  rw [Nat.card_eq_fintype_card] at h
  simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr h

lemma fixed_fourth (b : CPoint n p → k) (hb : Public b) (h : CPoint n p) :
    uavg (fun X : CInput n p => (offDeriv (cubicPhase b X) h)^4) ≤ 60 := by
  by_cases hn : h = 0
  · subst h
    simp [offDeriv, uavg_const]
  obtain ⟨i,hi⟩ := pivot hn
  let s := AltForm.Split.onKer h (coordMap i) hi
  have hu := obs_uniform h s.i s.P s.Pi i hi s.Li (fun A => (A.nullSize : ℝ)^2)
  calc
    _ ≤ uavg (fun X => 4 * ((obs h s.i X).nullSize : ℝ)^2) := by
      apply uavg_mono
      intro X
      have hs : (polar X h).nullSize = 2 * (obs h s.i X).nullSize := null_split X s
      have hd := off_bound b hb X h
      rw [hs, Nat.cast_mul, Nat.cast_ofNat] at hd
      have hds := pow_le_pow_left₀ (sq_nonneg _) hd 2
      nlinarith only [hds]
    _ = 4 * uavg (fun A : AltForm (ker (coordMap i)) => (A.nullSize : ℝ)^2) := by
      rw [uavg_mul, hu]
    _ ≤ 60 := by linarith only [alt_average (ker (coordMap i))]

theorem fourth (b : CPoint n p → k) (hb : Public b) :
    uavg (fun X : CInput n p => uavg (fun h => (offDeriv (cubicPhase b X) h)^4)) ≤ 60 := by
  rw [avg_swap]
  exact (uavg_mono (fixed_fourth b hb)).trans_eq (uavg_const _)

abbrev Controls (p : ℕ) := CDir p × CDir p

def controlIn (n p : ℕ) : Controls p →ₗ[k] CPoint n p where
  toFun w := ((0,w.1),w.2)
  map_add' x y := by simp
  map_smul' c x := by simp

def controlOut (n p : ℕ) : CPoint n p →ₗ[k] Controls p where
  toFun x := (x.1.2,x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma control_zero (w : Controls p) (j : Fin n) :
    cCoord (controlIn n p w) (Sum.inl j) = 0 := rfl

def bad (X : CInput n p) : Finset (CPoint n p) :=
  Finset.univ.filter (fun h => h.1.1 = 0 ∨ 2^11 ≤ (obs h (controlIn n p) X).nullSize)

lemma good_of_not_bad {X : CInput n p} {h : CPoint n p} (hh : h ∉ bad X) :
    h.1.1 ≠ 0 ∧ (obs h (controlIn n p) X).nullSize < 2^11 := by
  simpa [bad,not_or] using hh

lemma obs_same {X Y : CInput n p} (hs : cubicSide X = cubicSide Y) (h : CPoint n p) :
    obs h (controlIn n p) X = obs h (controlIn n p) Y := by
  have hcontrol (i : Fin p ⊕ Fin p) (j l : CSite n p) :
      cEntry X {Sum.inr i, j, l} = cEntry Y {Sum.inr i, j, l} :=
    congrFun hs (i,j,l)
  apply Subtype.ext
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change bit X h (controlIn n p u) (controlIn n p v) =
    bit Y h (controlIn n p u) (controlIn n p v)
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨i,j,l,-,-,-,he⟩ := Finset.card_eq_three.mp
    (Finset.mem_powersetCard.mp t.property).2
  rw [← cEntry_val X t, ← cEntry_val Y t, he]
  rcases i with i|i
  · rcases j with j|j
    · rcases l with l|l
      · simp only [d3_term t he, control_zero, zero_mul, add_zero, mul_zero]
      · rw [show ({Sum.inl i,Sum.inl j,Sum.inr l} : Finset (CSite n p)) =
             {Sum.inr l, Sum.inl i, Sum.inl j} by
              ext a
              simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, hcontrol]
    · rw [Finset.insert_comm, hcontrol]
  · rw [hcontrol]

theorem mask_same {X Y : CInput n p} (hs : cubicSide X = cubicSide Y) : bad X = bad Y := by
  simp only [bad, obs_same hs]


lemma alt_tail (W : Type*) [AddCommGroup W] [Module k W] [Finite W] :
    uavg (fun A : AltForm W => if 2^11 ≤ A.nullSize then 1 else 0) ≤ 1/1000000 := by
  let s := Finset.univ.filter (fun A : AltForm W => 2^11 ≤ A.nullSize)
  have h := AltForm.nullity_count W
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card] at h
  have hx : 1000000 * s.card ≤ Fintype.card (AltForm W) := by
    change 2^55 * s.card ≤ 4*Fintype.card (AltForm W) at h
    omega
  have hy : (1000000 : ℝ) * s.card ≤ Fintype.card (AltForm W) := by exact_mod_cast hx
  have hc : (0:ℝ) < Fintype.card (AltForm W) := by exact_mod_cast Fintype.card_pos
  calc
    _ = uavg (fun A => if A ∈ s then 1 else 0) := by simp only [s, Finset.mem_filter,
      Finset.mem_univ, true_and]
    _ ≤ _ := by
      rw [uavg_ind, div_le_iff₀ hc]
      linarith only [hy]

lemma fixed_bad (h : CPoint n p) :
    uavg (fun X : CInput n p => mark (bad X) h) ≤
      (if h.1.1 = 0 then 1 else 0) + 1/1000000 := by
  by_cases hn : h.1.1 = 0
  · simp [mark,bad, hn, uavg_const]
  have hp : ∃ j, h.1.1 j = 1 := by
    by_contra hc
    apply hn
    funext j
    exact (show ∀ a : k, a ≠ 1 → a = 0 by decide) _ (fun e => hc ⟨j,e⟩)
  obtain ⟨j,hj⟩ := hp
  have hu := obs_uniform h (controlIn n p) (controlOut n p) (fun _ => rfl)
    (Sum.inl j) hj (fun _ => rfl) (fun A => if 2^11 ≤ A.nullSize then 1 else 0)
  simp only [mark,bad, Finset.mem_filter, Finset.mem_univ, true_and, hn, false_or, if_false,
    zero_add]
  exact hu.trans_le (alt_tail _)

lemma core_origin (n p : ℕ) :
    uavg (fun h : CPoint n p => if h.1.1 = 0 then 1 else 0) = 1 / (2:ℝ)^n := by
  rw [uavg_prod]
  simp only [uavg_const]
  rw [uavg_prod]
  have hi (x : CDir n) : uavg (fun _ : CDir p => if x = 0 then 1 else 0) =
      if x = 0 then 1 else 0 := uavg_const _
  simp only [hi]
  simp [uavg, CDir, Fintype.card_fun, ZMod.card]

theorem bad_bound (n p : ℕ) (hn : 18 ≤ n) :
    uavg (fun X : CInput n p => frac (bad X)) ≤ 1/100000 := by
  simp only [← avg_mark]
  rw [avg_swap]
  have hz := uavg_mono (fixed_bad (n:=n) (p:=p))
  rw [uavg_add, uavg_const, core_origin] at hz
  have hp : (2:ℝ)^18 ≤ 2^n := by exact pow_le_pow_right₀ (by norm_num) hn
  have hh := one_div_le_one_div_of_le (show (0:ℝ)<2^18 by norm_num) hp
  linarith only [hz,hh]

end
end GP.Nonlinear.SpectralCubic
