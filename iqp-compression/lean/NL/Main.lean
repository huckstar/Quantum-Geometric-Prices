import NL.Uniform
import NL.Extensions
import NL.VariableLength
import NL.Coverage
import NL.Parameters
import NL.BlockUniform
import NL.CubicMoments
import NL.Price
import NL.SpectralBounds

/-!
# Nonlinear compression of cubic IQP output laws

The encoder is arbitrary. Its output chooses an arbitrary real function,
subject only to a cardinality bound and the average total variation criterion
for the rescaled laws. No computational hypothesis is used.

The large-size bound is written with natural subtraction and a cube so
the statement needs no rounding convention for fractional powers.
-/
namespace GP.Nonlinear
open Finset
open scoped Classical
noncomputable section
universe u

/-- The output probability of one computational basis string. -/
def iqpPMF {n p : ℕ} (b : CPoint n p → ZMod 2) (X : CInput n p) (y : CPoint n p) : ℝ :=
  (∑ x, walSign (cubicPhase b X x + (productChar n p).dot x y))^2 /
    (2:ℝ)^(2*(n+2*p))

lemma iqpPMF_density {n p : ℕ} (b : CPoint n p → ZMod 2)
    (X : CInput n p) (y : CPoint n p) :
    iqpPMF b X y = law b X y / (Fintype.card (CPoint n p) : ℝ) := by
  unfold law cubicWalsh spectralDensity walRaw BinaryChar.eval iqpPMF
  simp only [walSign_add]
  rw [show Fintype.card (WalshPoint n p) = 2^(n+2*p) from Rows.card_points n p,
    Nat.cast_pow, Nat.cast_ofNat, two_mul (n+2*p),pow_add]
  ring

theorem iqpPMF_normalized {n p : ℕ} (b : CPoint n p → ZMod 2) (X : CInput n p) :
    (∀ y, 0 ≤ iqpPMF b X y) ∧ (∑ y, iqpPMF b X y) = 1 := by
  constructor
  · intro y
    unfold iqpPMF
    positivity
  · simp only [iqpPMF_density, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv]
    exact cubicWalsh_normalized (cubicPhase b X)

lemma iqpPMF_tv {n p : ℕ} (b : CPoint n p → ZMod 2) (X : CInput n p)
    (Q : CPoint n p → ℝ) :
    densityTV (law b X) (fun y => (Fintype.card (CPoint n p) : ℝ) * Q y) =
    (∑ y, |iqpPMF b X y - Q y|) / 2 := by
  have h : (0:ℝ) < (Fintype.card (CPoint n p) : ℝ) := by positivity
  rw [densityTV,uavg,div_eq_mul_inv _ (Fintype.card (WalshPoint n p) : ℝ),sum_mul]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [← div_eq_mul_inv,iqpPMF_density,← abs_of_pos h,← abs_div,abs_of_pos h,sub_div,
    mul_div_cancel_left₀ _ h.ne']

/-- A finite bound with explicit moment and amplification budgets. -/
theorem nonlinear_price {n p s d t k : ℕ} {Z : Type u} [Fintype Z]
    (b : CPoint n p → ZMod 2) (hb : SpectralCubic.Public b)
    (hsize : 10000*(n+2*p+1)^64 ≤ 2^(n+2*p)) (hn : 18 ≤ n)
    (hbudget : Moment.Budget n p s d) (hs : 50 ≤ s)
    (hcut : p*s+5*s^2+8 ≤ 60*p*s) (ht : t+14 ≤ p)
    (hd : n+2*(1+(n+2*p)+(n+2*p)^2)+p*t+8 ≤ d*t)
    (encode : CInput n p → Z) (Q : Z → CPoint n p → ℝ) (hz : Fintype.card Z ≤ 2^k)
    (he : uavg (fun x => densityTV (law b x) (Q (encode x))) ≤ 1/100) :
    (n+2*p).choose 3 ≤ k + 2*p*(n+2*p)^2 + (n^2+200*p*n^2+12*n+12*n^2) + 7 := by
  letI := drawFintype n p
  obtain ⟨G,hg,hprobe⟩ := coverage n p (ProbeOK b SpectralCubic.bad)
    (fun M => GoodCore (drawCore M) s)
    (drawCore_coverage n p s hbudget.big hs hbudget.pos hcut)
    (offsets_good b hb hbudget ht hd)
  obtain ⟨h2,h3⟩ := cubic_moments b hsize
  exact finite_price b SpectralCubic.bad (fun _ _ h => SpectralCubic.mask_same h)
    h2 h3 (SpectralCubic.fourth b hb) (SpectralCubic.bad_bound n p hn)
    G hg hprobe encode Q hz he

/-- For every sufficiently large number of qubits, choose the coordinate
partition once, before the public phase, code alphabet, encoder and decoder. -/
theorem nonlinear_price_large (m : ℕ) (hm : 100000000^3 ≤ m) :
    ∃ n p : ℕ, n+2*p = m ∧
    ∀ (b : CPoint n p → ZMod 2), SpectralCubic.Public b →
    ∀ {Z : Type u} [Fintype Z] {k : ℕ} (encode : CInput n p → Z) (Q : Z → CPoint n p → ℝ),
      Fintype.card Z ≤ 2^k →
      uavg (fun x => densityTV (law b x) (Q (encode x))) ≤ 1/100 →
      (m.choose 3 - k)^3 ≤ 4100000^3*m^8 := by
  obtain ⟨n,p,s,d,t,hpart,hsize,hn,hbudget,hs,hcut,ht,hd,hover⟩ := Parameters.exists_large m hm
  refine ⟨n,p,hpart,?_⟩
  intro b hb Z inst k encode Q hz he
  rw [← hpart] at hsize
  have h := nonlinear_price b hb hsize hn hbudget hs hcut ht hd encode Q hz he
  rw [hpart] at h hover
  apply le_trans _ hover
  apply Nat.pow_le_pow_left
  omega

/-- The same price in standard probability mass and total variation notation. -/
theorem nonlinear_price_tv (m : ℕ) (hm : 100000000^3 ≤ m) :
    ∃ n p : ℕ, n+2*p = m ∧
    ∀ (b : CPoint n p → ZMod 2), SpectralCubic.Public b →
    ∀ {Z : Type u} [Fintype Z] {k : ℕ} (encode : CInput n p → Z) (Q : Z → CPoint n p → ℝ),
      Fintype.card Z ≤ 2^k →
      uavg (fun X => (∑ y, |iqpPMF b X y - Q (encode X) y|) / 2) ≤ 1/100 →
      (m.choose 3 - k)^3 ≤ 4100000^3*m^8 := by
  obtain ⟨n,p,hpart,h⟩ := nonlinear_price_large.{u} m hm
  refine ⟨n,p,hpart,?_⟩
  intro b hb Z inst k encode Q hz he
  apply h b hb encode (fun z y => (Fintype.card (CPoint n p) : ℝ) * Q z y) hz
  simpa only [iqpPMF_tv] using he

/-- The same lower bound holds under random encoding when error is averaged
after taking the distance from the output law for each stored message. -/
theorem nonlinear_price_randomized (m : ℕ) (hm : 100000000^3 ≤ m) :
    ∃ n p : ℕ, n+2*p = m ∧
    ∀ (b : CPoint n p → ZMod 2), SpectralCubic.Public b →
    ∀ {Z : Type u} [Fintype Z] {k : ℕ} (w : CInput n p → Z → ℝ) (Q : Z → CPoint n p → ℝ),
      (∀ X z, 0 ≤ w X z) → (∀ X, ∑ z, w X z = 1) → Fintype.card Z ≤ 2^k →
      uavg (fun X => ∑ z, w X z * ((∑ y, |iqpPMF b X y - Q z y|) / 2)) ≤ 1/100 →
      (m.choose 3 - k)^3 ≤ 4100000^3*m^8 := by
  obtain ⟨n,p,hpart,h⟩ := nonlinear_price_tv.{u} m hm
  refine ⟨n,p,hpart,?_⟩
  intro b hb Z inst k w Q hw hn hz he
  obtain ⟨C,hC⟩ := deterministic_choice (fun X z => (∑ y, |iqpPMF b X y - Q z y|) / 2) w hw hn
  exact h b hb C Q hz ((uavg_mono hC).trans he)


/-- Every fixed target A/(A+1) below one holds beyond the displayed size. -/
theorem nonlinear_price_rate (A m : ℕ) (hm : 100000000^3 ≤ m)
    (ha : (24*(A+1)*4100000)^3 ≤ m) :
    ∃ n p : ℕ, n+2*p = m ∧
    ∀ (b : CPoint n p → ZMod 2), SpectralCubic.Public b →
    ∀ {Z : Type u} [Fintype Z] {k : ℕ} (encode : CInput n p → Z) (Q : Z → CPoint n p → ℝ),
      Fintype.card Z ≤ 2^k →
      uavg (fun X => (∑ y, |iqpPMF b X y - Q (encode X) y|) / 2) ≤ 1/100 →
      A * m.choose 3 ≤ (A+1)*k := by
  obtain ⟨n,p,hpart,h⟩ := nonlinear_price_tv.{u} m hm
  refine ⟨n,p,hpart,?_⟩
  intro b hb Z inst k encode Q hz he
  exact Parameters.leading_rate_gap A (by omega) ha (h b hb encode Q hz he)

/-- Expected-length version for arbitrary binary strings with no prefix hypothesis. -/
theorem nonlinear_price_variable (m : ℕ) (hm : 100000000^3 ≤ m) :
    ∃ n p H : ℕ, n+2*p = m ∧ (H+7)^3 ≤ 4100000^3*m^8 ∧
    ∀ (b : CPoint n p → ZMod 2), SpectralCubic.Public b →
    ∀ (encode : CInput n p → List Bool) (Q : List Bool → CPoint n p → ℝ),
      uavg (fun X => (∑ y, |iqpPMF b X y - Q (encode X) y|) / 2) ≤ 1/100 →
      ((m.choose 3 : ℕ) : ℝ) ≤ 200 * uavg (fun x => ((encode x).length : ℝ)) + H + 8 := by
  obtain ⟨n,p,s,d,t,hpart,hsize,hn,hbudget,hs,hcut,ht,hd,hover⟩ := Parameters.exists_large m hm
  refine ⟨n,p,_,hpart,hover,?_⟩
  intro b hb encode Q he
  rw [← hpart] at hsize ⊢
  letI := drawFintype n p
  obtain ⟨G,hg,hprobe⟩ := coverage n p (ProbeOK b SpectralCubic.bad)
    (fun M => GoodCore (drawCore M) s)
    (drawCore_coverage n p s hbudget.big hs hbudget.pos hcut)
    (offsets_good b hb hbudget ht hd)
  obtain ⟨h2,h3⟩ := cubic_moments b hsize
  apply VariableLength.finite_mean_price b SpectralCubic.bad (fun _ _ h => SpectralCubic.mask_same h)
    h2 h3 (SpectralCubic.fourth b hb) (SpectralCubic.bad_bound n p hn)
    G hg hprobe encode (fun z y => (Fintype.card (CPoint n p) : ℝ) * Q z y)
  simpa only [iqpPMF_tv] using he


/-- A fixed interpreter may read a string of g instructions, each chosen from
at most 2^w possibilities. Wire selections and constants count in the alphabet.
Shorter programs can be padded if the alphabet contains a no-op. -/
theorem nonlinear_price_program (m : ℕ) (hm : 100000000^3 ≤ m) :
    ∃ n p : ℕ, n+2*p = m ∧
    ∀ (b : CPoint n p → ZMod 2), SpectralCubic.Public b →
    ∀ {I : Type u} [Fintype I] {g w : ℕ}
      (compile : CInput n p → Fin g → I) (run : (Fin g → I) → CPoint n p → ℝ),
      Fintype.card I ≤ 2^w →
      uavg (fun X => (∑ y, |iqpPMF b X y - run (compile X) y|) / 2) ≤ 1/100 →
      (m.choose 3 - w*g)^3 ≤ 4100000^3*m^8 := by
  obtain ⟨n,p,hpart,h⟩ := nonlinear_price_tv.{u} m hm
  refine ⟨n,p,hpart,?_⟩
  intro b hb I inst g w compile run hi he
  apply h b hb compile run _ he
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left hi _

end
end GP.Nonlinear
