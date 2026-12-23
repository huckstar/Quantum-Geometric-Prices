import NL.SpectralBounds
import NL.BlockGood
import NL.Price

/-! Guessing the two full derivatives at one main direction substitutes
for guessing all the affine control coefficients separately. -/
namespace GP.Nonlinear.Probe
open SpectralCubic Module LinearMap Finset
open scoped Classical
noncomputable section
local notation "k" => ZMod 2
variable {n p : ℕ}

def main (p : ℕ) : CDir n →ₗ[k] CPoint n p where
  toFun x := ((x,0),0)
  map_add' x y := by simp
  map_smul' r x := by simp

def delta (b : CPoint n p → k) (X : CInput n p) (a : CDir n) (x : CPoint n p) :=
  cubicPhase b X (x+main p a) - cubicPhase b X x

def dp (b : CPoint n p → k) (X : CInput n p) (a : CDir n) (x : CDir n) :=
  delta b X a (main p x)

def pair (b : CPoint n p → k) (X Y : CInput n p) (a : CDir n) : PairQ n :=
  fun i => if i then dp b Y a else dp b X a

theorem delta_spec (b : CPoint n p → k) (hb : SpectralCubic.Public b)
    (X : CInput n p) (a : CDir n) (x y : CPoint n p) :
    delta b X a (x+y) - delta b X a x - delta b X a y + delta b X a 0 =
      (polar X (main p a)).form x y := by
  rw [polar_apply,← bit_spec b hb]
  simp only [delta,zero_add,d3]

abbrev Code (n p : ℕ) := k × (CSite n p → k) × (CSite n p × CSite n p → k)
abbrev Guess (n p : ℕ) := CDir n × Code n p × Code n p

def bits (n p : ℕ) := n+2*(1+(n+2*p)+(n+2*p)^2)

theorem card_guess (n p : ℕ) : Fintype.card (Guess n p) = 2^bits n p := by
  simp only [Guess,Code,CDir,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    card_cSite,bits,sq]
  conv_rhs => rw [two_mul (1 + (n+2*p) + (n+2*p)*(n+2*p)), pow_add, pow_add]
  have he : 2^(1 + (n+2*p) + (n+2*p)*(n+2*p)) =
      2 * (2^(n+2*p) * 2^((n+2*p)*(n+2*p))) := by rw [pow_add, pow_add, pow_one, mul_assoc]
  rw [he]

def code (b : CPoint n p → k) (X : CInput n p) (a : CDir n) : Code n p :=
  (delta b X a 0, fun i => delta b X a (basisPoint i),
   fun ij => (polar X (main p a)).form (basisPoint ij.1) (basisPoint ij.2))

def guess (b : CPoint n p → k) (X Y : CInput n p) (a : CDir n) : Guess n p :=
  (a,code b X a,code b Y a)

theorem code_inj (b : CPoint n p → k) (hb : SpectralCubic.Public b)
    {X Y : CInput n p} {a : CDir n} (he : code b X a = code b Y a) :
    delta b X a = delta b Y a := by
  have hz : delta b X a 0 = delta b Y a 0 := congrArg Prod.fst he
  have hl (i) : delta b X a (basisPoint i) = delta b Y a (basisPoint i) :=
    congrFun (congrArg (fun z => z.2.1) he) i
  have hm (i j) : (polar X (main p a)).form (basisPoint i) (basisPoint j) =
      (polar Y (main p a)).form (basisPoint i) (basisPoint j) :=
    congrFun (congrArg (fun z => z.2.2) he) (i,j)
  have hf (x y) : (polar X (main p a)).form x y = (polar Y (main p a)).form x y := by
    rw [← coords_sum x,← coords_sum y]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hm]
  let L : CPoint n p →ₗ[k] k := {
    toFun x := delta b X a x - delta b Y a x
    map_add' x y := by
      have ht := hf x y
      rw [← delta_spec b hb,← delta_spec b hb,hz] at ht
      linear_combination ht
    map_smul' c x := by
      rcases (show ∀ t : k, t=0 ∨ t=1 by decide) c with rfl|rfl <;> simp [hz] }
  funext x
  have h0 (i) : L (basisPoint i) = 0 := sub_eq_zero.mpr (hl i)
  apply sub_eq_zero.mp
  change L x = 0
  rw [← coords_sum x]
  simp [map_sum,h0]

/-- Coefficients of the polar form on the main register. -/
def mat (X : CInput n p) (a : CDir n) (i j : Fin n) :=
  (polar X (main p a)).form (main p (Pi.single i 1)) (main p (Pi.single j 1))

lemma dp_polar (b : CPoint n p → k) (hb : SpectralCubic.Public b) (X : CInput n p)
    (a : CDir n) : HasPolar (dp b X a) (mat X a) := by
  intro x y
  simp only [dp, map_add, map_zero, delta_spec b hb]
  rw [polar_apply, bit_symm, ← polar_apply]
  have hs (z : CDir n) : (∑ i, z i • (Pi.single i 1 : CDir n)) = z := by
    simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using (Pi.basisFun k (Fin n)).sum_repr z
  conv_lhs => rw [← hs x, ← hs y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold mat
  ring

lemma mat_sub (b : CPoint n p → k) (hb : SpectralCubic.Public b) (X Y : CInput n p)
    (a : CDir n) (i j : Fin n) :
    mat X a i j - mat Y a i j = (cubicTensor X - cubicTensor Y) a i j := by
  have hd (x : CDir n) : phaseDiff
      (fun w => cubicPhase b X ((w,0),0) - cubicPhase b Y ((w,0),0)) a x =
      delta b X a (main p x) - delta b Y a (main p x) := by
    simp only [phaseDiff, delta, ← map_add]
    change cubicPhase b X (main p (x+a)) - cubicPhase b Y (main p (x+a)) -
      (cubicPhase b X (main p x) - cubicPhase b Y (main p x)) = _
    abel
  rw [← polar_cubicPhase b X Y, polarBit_as_polar]
  simp only [mat, ← delta_spec b hb, hd, map_add, map_zero]
  abel

theorem pair_polar (b : CPoint n p → k) (hb : SpectralCubic.Public b) (X Y : CInput n p)
    (a : CDir n) : ∃ E, PairPolar (pair b X Y a) E ((cubicTensor X - cubicTensor Y) a) := by
  refine ⟨mat X a, dp_polar b hb X a, ?_⟩
  have he : mat X a + (fun i j => (cubicTensor X - cubicTensor Y) a i j) = mat Y a := by
    funext i j
    change mat X a i j + (cubicTensor X - cubicTensor Y) a i j = mat Y a i j
    rw [← mat_sub b hb, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, ← add_assoc,
      (show ∀ x : k, x + x = 0 by decide) _, zero_add]
  change HasPolar (dp b Y a) (mat X a + (fun i j => (cubicTensor X - cubicTensor Y) a i j))
  rw [he]
  exact dp_polar b hb Y a

theorem rank_row (D : CMat n) : finrank k (range (rowLinear D)) = D.rank := by
  have he : rowLinear D = D.mulVecLin := by
    ext x i
    simp [rowLinear, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [he]
  rfl

end
end GP.Nonlinear.Probe
