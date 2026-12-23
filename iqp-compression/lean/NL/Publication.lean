import NL.Main

/-!
# Nonlinear compression on arbitrary wire labels

The published interface uses a finite set of wire labels, with one binary
coefficient per unordered three-element subset. Its probability law is given
by the squared Walsh sum. The proof transports both the coefficients and
the measured strings along bijections, so the auxiliary wire partition does
not occur in the hypotheses or conclusions.
-/
namespace GP.Nonlinear.Publication
open Finset
open scoped Classical
noncomputable section
universe u v
local notation "𝔽" => ZMod 2

abbrev Word (ι : Type u) := ι → 𝔽
abbrev Triple (ι : Type u) [Fintype ι] := ↥((univ : Finset ι).powersetCard 3)
abbrev Input (ι : Type u) [Fintype ι] := Triple ι → 𝔽

variable {ι : Type u} [Fintype ι]

/-- Public constant, linear and quadratic terms, followed by the unknown
cubic terms. To encode a quadratic gate, choose just one of the two orders
of its wires in Q. -/
def phase (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (X : Input ι) (x : Word ι) : 𝔽 :=
  c + (∑ i, L i * x i) + (∑ ij, Q ij * (x ij.1 * x ij.2)) +
    ∑ t, X t * ∏ i ∈ t.val, x i

variable [DecidableEq ι]

/-- Probability of a computational-basis word after the final Hadamards. -/
def pmf (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (X : Input ι) (y : Word ι) : ℝ :=
  (∑ x : Word ι, walSign (phase c L Q X x + ∑ i, x i * y i))^2 /
    (2:ℝ)^(2 * Fintype.card ι)

theorem card_input : Fintype.card (Input ι) = 2^((Fintype.card ι).choose 3) := by
  unfold Input Triple
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_powersetCard, card_univ]

namespace Relabel
variable {n p : ℕ} (e : CSite n p ≃ ι)

def word : CPoint n p ≃ Word ι where
  toFun x i := cCoord x (e.symm i)
  invFun w := (((fun i => w (e (Sum.inl i))), (fun j => w (e (Sum.inr (Sum.inl j))))),
    (fun k => w (e (Sum.inr (Sum.inr k)))))
  left_inv x := by
    simp only [Equiv.symm_apply_apply]
    rfl
  right_inv w := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    rcases j with j|j|j <;> rfl

omit [Fintype ι] [DecidableEq ι] in
lemma word_apply (x : CPoint n p) (i : CSite n p) : word e x (e i) = cCoord x i := by
  change cCoord x (e.symm (e i)) = _
  rw [Equiv.symm_apply_apply]

def triple : CTrip n p ≃ Triple ι :=
  e.finsetCongr.subtypeEquiv (by
    intro s
    simp only [mem_powersetCard, subset_univ, true_and, Equiv.finsetCongr_apply, card_map])

def input : CInput n p ≃ Input ι := (triple e).arrowCongr (Equiv.refl 𝔽)

omit [DecidableEq ι] in
lemma input_apply (X : CInput n p) (t : CTrip n p) : input e X (triple e t) = X t := by
  change X ((triple e).symm (triple e t)) = _
  rw [Equiv.symm_apply_apply]

def fixed (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) : CPoint n p → 𝔽 :=
  SpectralCubic.publicGates c (fun i => L (e i)) (fun ij => Q (e ij.1, e ij.2))

omit [Fintype ι] [DecidableEq ι] in
lemma fixed_public (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) :
    SpectralCubic.Public (fixed e c L Q) := SpectralCubic.public_gates _ _ _

omit [DecidableEq ι] in
lemma phase_eq (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (X : CInput n p) (x : CPoint n p) :
    cubicPhase (fixed e c L Q) X x = phase c L Q (input e X) (word e x) := by
  unfold cubicPhase fixed SpectralCubic.publicGates phase
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (c + ·) ?_) ?_) ?_
  · exact Fintype.sum_equiv e _ _ (fun i => by rw [word_apply])
  · apply Fintype.sum_equiv (e.prodCongr e)
    intro ij
    change Q (e ij.1, e ij.2) * _ = Q (e ij.1, e ij.2) * (word e x (e ij.1) * word e x (e ij.2))
    rw [word_apply, word_apply]
  · apply Fintype.sum_equiv (triple e)
    intro t
    rw [input_apply]
    change _ = X t * ∏ i ∈ t.val.map e.toEmbedding, word e x i
    rw [prod_map]
    simp only [Equiv.toEmbedding_apply, word_apply]

omit [DecidableEq ι] in
lemma dot_eq (x y : CPoint n p) :
    (productChar n p).dot x y = ∑ i, word e x i * word e y i := by
  have hs : (∑ i, cCoord x i * cCoord y i) = ∑ i, word e x i * word e y i :=
    Fintype.sum_equiv e _ _ (fun i => by rw [word_apply,word_apply])
  rw [← hs, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  rfl

lemma pmf_eq (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (X : CInput n p) (y : CPoint n p) :
    iqpPMF (fixed e c L Q) X y = pmf c L Q (input e X) (word e y) := by
  have hc := Fintype.card_congr e
  rw [card_cSite] at hc
  unfold iqpPMF pmf
  rw [hc]
  congr 2
  exact Fintype.sum_equiv (word e) _ _ (fun x => by rw [phase_eq, dot_eq e])

end Relabel


open Relabel

/-- The squared Walsh sum defines a probability law at every wire count. -/
theorem pmf_normalized (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (X : Input ι) :
    (∀ y, 0 ≤ pmf c L Q X y) ∧ (∑ y, pmf c L Q X y) = 1 := by
  let e : CSite (Fintype.card ι) 0 ≃ ι := Fintype.equivOfCardEq (by simp [card_cSite])
  obtain ⟨x,rfl⟩ := (input e).surjective X
  obtain ⟨hn,hs⟩ := iqpPMF_normalized (fixed e c L Q) x
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := (word e).surjective y
    rw [← pmf_eq]
    exact hn z
  · exact (Fintype.sum_equiv (word e) _ _ (pmf_eq e c L Q x)).symm.trans hs

private lemma avg_relabel {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : α → ℝ) (g : β → ℝ) (h : ∀ a, f a = g (e a)) : uavg f = uavg g := by
  rw [uavg, uavg, Fintype.sum_equiv e f g h, Fintype.card_congr e]

variable {Z : Type v} [Fintype Z] {k : ℕ}

/-- Near-full description length for arbitrary nonlinear stored messages.
The input is uniform over all binary cubic coefficient tables. Each message
selects one output law. The decoder can be an arbitrary real-valued table. -/
theorem price_tv (hm : 100000000^3 ≤ Fintype.card ι)
    (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (encode : Input ι → Z)
    (decode : Z → Word ι → ℝ) (hz : Fintype.card Z ≤ 2^k)
    (he : uavg (fun X => (∑ y, |pmf c L Q X y - decode (encode X) y|) / 2) ≤ 1/100) :
    ((Fintype.card ι).choose 3 - k)^3 ≤ 4100000^3 * (Fintype.card ι)^8 := by
  obtain ⟨n,p,hpart,h⟩ := nonlinear_price_tv.{v} (Fintype.card ι) hm
  let e : CSite n p ≃ ι := Fintype.equivOfCardEq ((card_cSite n p).trans hpart)
  apply h (fixed e c L Q) (fixed_public e c L Q)
    (fun X => encode (input e X)) (fun z y => decode z (word e y)) hz
  refine le_trans (le_of_eq (avg_relabel (input e) _ _ ?_)) he
  intro X
  exact congrArg (· / 2) (Fintype.sum_equiv (word e) _ _ (fun y => by rw [pmf_eq]))

/-- Arbitrary randomization of the stored message, with TV measured for
each resulting law before averaging over messages. -/
theorem price_randomized (hm : 100000000^3 ≤ Fintype.card ι)
    (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (w : Input ι → Z → ℝ)
    (decode : Z → Word ι → ℝ) (hw : ∀ X z, 0 ≤ w X z) (hn : ∀ X, ∑ z, w X z = 1)
    (hz : Fintype.card Z ≤ 2^k)
    (he : uavg (fun X => ∑ z, w X z * ((∑ y, |pmf c L Q X y - decode z y|) / 2)) ≤ 1/100) :
    ((Fintype.card ι).choose 3 - k)^3 ≤ 4100000^3 * (Fintype.card ι)^8 := by
  obtain ⟨f,hf⟩ := deterministic_choice (fun X z => (∑ y, |pmf c L Q X y - decode z y|) / 2)
    w hw hn
  exact price_tv hm c L Q f decode hz ((uavg_mono hf).trans he)

/-- A fixed interpreter with g instructions from a finite alphabet. Each
instruction includes all wire addresses and parameters supplied to it. -/
theorem price_program {I : Type v} [Fintype I] {g w : ℕ}
    (hm : 100000000^3 ≤ Fintype.card ι) (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽)
    (compile : Input ι → Fin g → I) (run : (Fin g → I) → Word ι → ℝ)
    (hi : Fintype.card I ≤ 2^w)
    (he : uavg (fun X => (∑ y, |pmf c L Q X y - run (compile X) y|) / 2) ≤ 1/100) :
    ((Fintype.card ι).choose 3 - w*g)^3 ≤ 4100000^3 * (Fintype.card ι)^8 := by
  apply price_tv hm c L Q compile run _ he
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left hi _

/-- Every fixed fraction A/(A+1) of the original number of independent
cubic bits is necessary beyond an explicit size. -/
theorem price_rate (A : ℕ) (hm : 100000000^3 ≤ Fintype.card ι)
    (ha : (24*(A+1)*4100000)^3 ≤ Fintype.card ι)
    (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (encode : Input ι → Z)
    (decode : Z → Word ι → ℝ) (hz : Fintype.card Z ≤ 2^k)
    (he : uavg (fun X => (∑ y, |pmf c L Q X y - decode (encode X) y|) / 2) ≤ 1/100) :
    A * (Fintype.card ι).choose 3 ≤ (A+1)*k :=
  Parameters.leading_rate_gap A (by omega) ha (price_tv hm c L Q encode decode hz he)


/-- A linear lower bound on mean description length, valid even when the
binary words need not be prefix-free. The positive part is cubed to express
the same explicit lower-order term without a rounding convention. -/
theorem price_variable (hm : 100000000^3 ≤ Fintype.card ι)
    (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽) (encode : Input ι → List Bool)
    (decode : List Bool → Word ι → ℝ)
    (he : uavg (fun X => (∑ y, |pmf c L Q X y - decode (encode X) y|) / 2) ≤ 1/100) :
    (max 0 ((((Fintype.card ι).choose 3 : ℕ) : ℝ) -
      200 * uavg (fun X => ((encode X).length : ℝ)) - 1))^3 ≤
      (4100000:ℝ)^3 * (Fintype.card ι : ℝ)^8 := by
  obtain ⟨n,p,H,hpart,hH,h⟩ := nonlinear_price_variable (Fintype.card ι) hm
  let e : CSite n p ≃ ι := Fintype.equivOfCardEq ((card_cSite n p).trans hpart)
  have hd := h (fixed e c L Q) (fixed_public e c L Q)
    (fun X => encode (input e X)) (fun z y => decode z (word e y)) (by
      refine le_trans (le_of_eq (avg_relabel (input e) _ _ ?_)) he
      intro X
      exact congrArg (· / 2) (Fintype.sum_equiv (word e) _ _ (fun y => by rw [pmf_eq])))
  have hm' : uavg (fun X => ((encode (input e X)).length : ℝ)) =
      uavg (fun X => ((encode X).length : ℝ)) := avg_relabel (input e) _ _ (fun _ => rfl)
  rw [hm'] at hd
  have hH' : ((H:ℝ)+7)^3 ≤ (4100000:ℝ)^3 * (Fintype.card ι : ℝ)^8 := by exact_mod_cast hH
  refine le_trans (pow_le_pow_left₀ (le_max_left 0 _) ?_ 3) hH'
  exact max_le (by positivity) (by linarith only [hd])


/-- A dictionary approximating the fitted output laws must pay the same
price after allocating part of the TV budget to the dictionary error. -/
theorem price_net {ε η : ℝ} (hm : 100000000^3 ≤ Fintype.card ι)
    (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽)
    (A : Input ι → Word ι → ℝ) (dictionary : Z → Word ι → ℝ)
    (hz : Fintype.card Z ≤ 2^k) (hbudget : ε + η ≤ 1/100)
    (hfit : uavg (fun X => (∑ y, |pmf c L Q X y - A X y|) / 2) ≤ ε)
    (hnet : ∀ X, ∃ z, (∑ y, |A X y - dictionary z y|) / 2 ≤ η) :
    ((Fintype.card ι).choose 3 - k)^3 ≤ 4100000^3 * (Fintype.card ι)^8 := by
  choose encode henc using hnet
  apply price_tv hm c L Q encode dictionary hz
  calc
    _ ≤ uavg (fun X => (∑ y, |pmf c L Q X y - A X y|) / 2 + η) := by
      apply uavg_mono
      intro X
      have htri := sum_le_sum (s:=univ) (fun y _ =>
        abs_sub_le (pmf c L Q X y) (A X y) (dictionary (encode X) y))
      rw [sum_add_distrib] at htri
      linarith only [htri,henc X]
    _ ≤ 1/100 := by
      rw [uavg_add, uavg_const]
      exact (add_le_add_right hfit η).trans hbudget

/-- A covering-number lower bound for an arbitrary model family. Its
parameter set Ω may be infinite. Only the covering dictionary is finite.
The dictionary centers need not themselves be members of the family. -/
theorem price_cover {Ω : Type*} {ε η : ℝ} (hm : 100000000^3 ≤ Fintype.card ι)
    (c : 𝔽) (L : ι → 𝔽) (Q : ι × ι → 𝔽)
    (model : Ω → Word ι → ℝ) (fit : Input ι → Ω) (dictionary : Z → Word ι → ℝ)
    (hz : Fintype.card Z ≤ 2^k) (hbudget : ε + η ≤ 1/100)
    (hfit : uavg (fun X => (∑ y, |pmf c L Q X y - model (fit X) y|) / 2) ≤ ε)
    (hcover : ∀ ω, ∃ z, (∑ y, |model ω y - dictionary z y|) / 2 ≤ η) :
    ((Fintype.card ι).choose 3 - k)^3 ≤ 4100000^3 * (Fintype.card ι)^8 :=
  price_net hm c L Q (model ∘ fit) dictionary hz hbudget hfit (fun X => hcover (fit X))

end
end GP.Nonlinear.Publication
