import NL.Guess
import NL.TrueWeight
import NL.Split
import NL.BlockDraw

/-! Two actual full derivatives determine a single masked test independent
of the offset draw. The coefficients of each weight are signed characters. -/
namespace GP.Nonlinear.Probe
open SpectralCubic Module LinearMap Finset
open scoped Classical
noncomputable section
local notation "k" => ZMod 2
variable {n p : ℕ}

def remPhase (b : CPoint n p → k) (R X : CInput n p) (h : CPoint n p)
    (x : CDir n) (w : Controls p) :=
  delta b X h.1.1 ((x,w.1),w.2) - dp b X h.1.1 x +
    (cubicPhase b R ((x,w.1),w.2) - cubicPhase b R ((x,w.1+h.1.2),w.2+h.2))

def wt (b : CPoint n p → k) (R X : CInput n p) (a : CDir n) (z : CDir p) : Weight n p :=
  fun u x => if ((a,z),u) ∈ bad X then 0 else
    (∑ w, walSign (remPhase b R X ((a,z),u) x w)) / (2:ℝ)^p

theorem affine (b : CPoint n p → k) (hb : SpectralCubic.Public b)
    (R X : CInput n p) (hr : Residual R) (h : CPoint n p) (w : Controls p) :
    ∃ (L : CDir n →ₗ[k] k) (c : k), ∀ x, remPhase b R X h x w = L x + c := by
  obtain ⟨l,c,hl⟩ := residual_affine b hb R hr w.1 w.2
  obtain ⟨l',c',hl'⟩ := residual_affine b hb R hr (w.1+h.1.2) (w.2+h.2)
  let v : CPoint n p := ((0,w.1),w.2)
  let a := h.1.1
  let L := ((polar X (main p a)).form v).comp (main p)
  refine ⟨L + l - l',delta b X a v - delta b X a 0 + (c-c'),?_⟩
  intro x
  have hv : v + main p x = ((x,w.1),w.2) := by simp [v,main,Prod.mk_add_mk]
  have hd := delta_spec b hb X a v (main p x)
  rw [hv] at hd
  rw [remPhase,dp,hl,hl',LinearMap.sub_apply,LinearMap.add_apply]
  change delta b X a _ - delta b X a (main p x) + _ =
    (polar X (main p a)).form v (main p x) + l x - l' x + _
  linear_combination hd

lemma abs_wal (x : k) : |walSign x| = 1 := by unfold walSign; split <;> simp

theorem expansion (b : CPoint n p → k) (hb : SpectralCubic.Public b)
    (R X : CInput n p) (hr : Residual R) (a : CDir n) (z : CDir p) :
    WeightExpansion (wt b R X a z) := by
  intro u
  by_cases hm : ((a,z),u) ∈ bad X
  · exact ⟨0,0,by simp,by simp [wt,hm]⟩
  choose L c hl using affine b hb R X hr ((a,z),u)
  let e : CDir (2*p) ≃ Controls p := Fintype.equivOfCardEq (by
    rw [card_controls, mul_comm 2 p]; simp [CDir,ZMod.card,pow_mul])
  refine ⟨fun t => walSign (c (e t)) / (2:ℝ)^p,fun t => L (e t),?_,?_⟩
  · simp only [abs_div,abs_wal,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2),
      sum_const,card_univ,nsmul_eq_mul,Fintype.card_congr e,card_controls]
    push_cast
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity),sq]
  · intro x
    rw [wt,if_neg hm]
    simp only [hl,walSign_add,div_eq_mul_inv,sum_mul]
    symm
    apply Fintype.sum_equiv e
    intro t
    ring


lemma quad_add (A B : Offset n) (x : CDir n) :
    quadVal (offDiag (A+B)) x = quadVal (offDiag A) x + quadVal (offDiag B) x := by
  rw [quadVal,quadVal,quadVal,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i.1=i.2 <;> simp [offDiag,h,add_mul]

theorem endpoint_eq (b : CPoint n p → k) (R : CInput n p)
    (M Z : Amplify.Draw p (Offset n)) (h : CPoint n p) (x : CDir n) (w : Controls p) :
    endpoint b (R+shift M Z) h x w =
      remPhase b R (R+shift M Z) h x w +
      (dp b (R+shift M Z) h.1.1 x + quadVal (offDiag (M h.2)) x +
        quadVal (offDiag (Z h.1.2)) x) := by
  rw [endpoint,remPhase]
  unfold dp delta
  simp only [main,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_add_mk,add_zero,
    cubicPhase_shift,map_add,quad_add]
  have he (a : k) : a+a=0 := by simpa only [ZMod.neg_eq_self_mod_two] using neg_add_cancel a
  have hz (a : k) : 2*a=0 := by rw [two_mul,he]
  linear_combination - hz (quadVal (offDiag (M h.2)) x) - hz (quadVal (offDiag (Z h.1.2)) x)

theorem endpoint_side (b : CPoint n p → k) (X Y : CInput n p)
    (hs : cubicSide X = cubicSide Y) (h : CPoint n p) (x : CDir n) (w : Controls p) :
    endpoint b Y h x w = endpoint b X h x w - dp b X h.1.1 x + dp b Y h.1.1 x := by
  simp only [endpoint,dp,delta,main,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk_add_mk,add_zero]
  linear_combination - same_control b X Y hs (x+h.1.1) w.1 w.2 +
    same_control b X Y hs x (w.1+h.1.2) (w.2+h.2)


def factor (b : CPoint n p → k) (Y : CInput n p) (M Z : Amplify.Draw p (Offset n))
    (h : CPoint n p) (x : CDir n) :=
    dp b Y h.1.1 x + quadVal (offDiag (M h.2)) x + quadVal (offDiag (Z h.1.2)) x

set_option maxHeartbeats 800000 in
theorem coincidence (b : CPoint n p → k) (R Y : CInput n p) (M Z : Amplify.Draw p (Offset n))
    (hs : cubicSide (R+shift M Z) = cubicSide Y) (a : CDir n) (z u : CDir p)
    (hh : ((a,z),u) ∉ bad (R+shift M Z)) (x : CDir n) :
    wt b R (R+shift M Z) a z u x * walSign (factor b Y M Z ((a,z),u) x) =
      (∑ w, walSign (endpoint b Y ((a,z),u) x w)) / (2:ℝ)^p := by
  rw [wt,if_neg hh,div_mul_eq_mul_div,sum_mul]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [← walSign_add, endpoint_side b _ _ hs, endpoint_eq]
  congr 1
  unfold factor
  ring

theorem wt_bound (b : CPoint n p → k) (hb : SpectralCubic.Public b)
    (R : CInput n p) (M Z : Amplify.Draw p (Offset n)) (a : CDir n) (z u : CDir p)
    (x : CDir n) : |wt b R (R+shift M Z) a z u x| ≤ (2:ℝ)^5 := by
  by_cases hh : ((a,z),u) ∈ bad (R+shift M Z)
  · simp [wt,hh]
  have ht := weight_bound b hb _ _ hh x
  rw [← coincidence b R _ M Z rfl a z u hh,abs_mul,abs_wal,mul_one] at ht
  exact ht


theorem wt_inj (b : CPoint n p → k) (hb : SpectralCubic.Public b)
    (R : CInput n p) (M Z Z' : Amplify.Draw p (Offset n)) (a : CDir n)
    (he : delta b (R+shift M Z) a = delta b (R+shift M Z') a) (z : CDir p) :
    wt b R (R+shift M Z) a z = wt b R (R+shift M Z') a z := by
  funext u x
  have hr (y : CDir n) (w : Controls p) :
      remPhase b R (R+shift M Z) ((a,z),u) y w =
      remPhase b R (R+shift M Z') ((a,z),u) y w := by simp only [remPhase,dp,he]
  have hm : ((a,z),u) ∈ bad (R+shift M Z) ↔ ((a,z),u) ∈ bad (R+shift M Z') := by
    apply bad_iff b hb _ _ _ 0
    intro w
    rw [endpoint_eq,endpoint_eq,hr]
    simp only [dp,he,add_zero]
    simp [quadVal]
  simp only [wt,hm,hr]

theorem test_identity (b : CPoint n p → k) (R Y : CInput n p)
    (M Z : Amplify.Draw p (Offset n)) (hs : cubicSide (R+shift M Z) = cubicSide Y)
    (a : CDir n) (z : CDir p) :
    coset b bad (R+shift M Z) Y a z =
    probeK (drawCore M) (pair b (R+shift M Z) Y a) (wt b R (R+shift M Z) a z)
      (offDiag (Z z)) := by
  unfold coset coreMean probeK
  congr 1
  funext u
  by_cases hh : ((a,z),u) ∈ bad (R+shift M Z)
  · simp [masked,hh,wt]
  have hy : ((a,z),u) ∉ bad Y := by rw [← mask_same hs]; exact hh
  rw [masked,if_neg hh, offCorrelation, offDeriv_endpoint _ _ _ hh,
      offDeriv_endpoint _ _ _ hy,Fintype.prod_bool]
  have he (Y' : CInput n p) (hs' : cubicSide (R+shift M Z) = cubicSide Y') (x : CDir n) :
      (∑ w, walSign (endpoint b Y' ((a,z),u) x w)) / (2:ℝ)^p =
      wt b R (R+shift M Z) a z u x *
        walSign (dp b Y' a x + (∑ j, u j * drawCore M j x) + quadVal (offDiag (Z z)) x) := by
    rw [← coincidence b R Y' M Z hs' a z u hh]
    unfold factor
    rw [shift_quad M]
    rfl
  simp only [he _ hs,he _ rfl, div_mul_div_comm, Real.mul_self_sqrt (by positivity : (0:ℝ)≤2^n),
    pairPhase,pair, if_true, Bool.false_eq_true,if_false]
  ring

end
end GP.Nonlinear.Probe

