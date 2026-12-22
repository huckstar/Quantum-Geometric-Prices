import GeometricPriceLean.IQPFaces
import GeometricPriceLean.IQPMixtureBase
import GeometricPriceLean.IQPComparison
import GeometricPriceLean.IQPOrthoLaw

/-! With a common Gaussian tilt, the product on a face only depends on the
sum and the squared norm. In a product of two face weights the Gaussian
second moment occurs once per common label. -/
noncomputable section
namespace GP.Face
open GP.Cubic GP.Paths GP.Adaptive GP.Single GP.Mixture GP.Smoothing Finset
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators NNReal
variable {m : ℕ}

def wt (c : ℝ) (v : ℝ≥0) (a : Site m → Bit) (S : Finset (Site m)) (X : Tape m) :=
  ∏ z ∈ S, bump c v (amp a X z)

theorem wt_pos (c : ℝ) (v : ℝ≥0) (a : Site m → Bit) (S : Finset (Site m)) (X : Tape m) :
    0 < wt c v a S X := prod_pos (fun _ _ => bump_pos _ _ _)

theorem wt_known (c : ℝ) (v : ℝ≥0) (a : Site m → Bit) (J : Finset (Fin m)) (X : Tape m)
    (y : Site m) : wt c v a (face J y) (complete J X) = wt c v a (face J y) X := by
  have h (x : ℝ) : (x-c)^2 = x^2 - 2*c*x + c^2 := by ring
  simp only [wt,bump,Mixture.kernel,prod_div_distrib,← Real.exp_sum,← sum_div, sum_neg_distrib,
    h,sum_add_distrib,sum_sub_distrib,← mul_sum,first,squares]

theorem orthog (a : Site m → Bit) (y z : Site m) :
    ∑ x, vec a y x * vec a z x = if y = z then 1 else 0 := by
  refine Eq.trans ?_ (walsh_inner y z)
  refine sum_congr rfl fun x _ => ?_
  have h (u : Site m) : walsh x u = walsh u x := by
    simp only [walsh,row_eval,mul_comm]
  rw [vec,vec,h,h,mul_mul_mul_comm,← sq,sign_sq,mul_one]

def sec (c : ℝ) (v : ℝ≥0) := normFactor c (v/2) / (normFactor c v)^2
theorem sec_pos (c : ℝ) (v : ℝ≥0) : 0 < sec c v :=
  div_pos (normFactor_pos _ _) (pow_pos (normFactor_pos _ _) _)

def scale (c : ℝ) (v : ℝ≥0) := max 1 (max (normFactor c v)⁻¹ (sec c v))
theorem scale_ge (c : ℝ) (v : ℝ≥0) : 1 ≤ scale c v := le_max_left _ _
theorem scale_sec (c : ℝ) (v : ℝ≥0) : sec c v ≤ scale c v :=
  le_trans (le_max_right _ _) (le_max_right _ _)

theorem raw_compare (a : Site m → Bit) (c : ℝ) (S : Finset (Site m))
    (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) (hd : (S.card:ℝ) ≤ u)
    (v : Site m → ℝ≥0) (hv : ∀ z, 1/u ≤ (v z:ℝ)) {A : ℝ} (hA : 0 ≤ A)
    (hupper : A ≤ Real.exp (u^6)) :
    |A * (𝔼 X, ∏ z ∈ S, Mixture.kernel c (v z) (amp a X z)) -
      A * (∏ z ∈ S, normFactor c (v z))| ≤ Real.exp (-(u^6)) := by
  let b : S → Site m → ℝ := fun z => vec a z.val
  have hb (i : S) (x) : |b i x| ≤ Moments.flatBound m (u^10) := by
    have he : |vec a i.val x| = 1 / Real.sqrt ((2:ℝ)^m) := by
      rw [← Real.sqrt_sq_eq_abs, vec_sq, site_card, Real.sqrt_div (by norm_num)]
      simp
    unfold b
    rw [he,Moments.flatBound]
    exact div_le_div_of_nonneg_right (Real.one_le_rpow (by norm_num) (by positivity))
      (by positivity)
  have h := Comparison.translated u hu hm (by simpa using hd : (Fintype.card S:ℝ) ≤ u)
    b (fun i => vec_norm _ _) hb (fun i => v i.val) (fun i => hv _) (fun _ => c) hA hupper
  have ho (i j : S) : ∑ x, b i x * b j x = if i = j then 1 else 0 := by
    simpa only [b,Subtype.val_inj] using orthog a i.val j.val
  let f (i : S) := Mixture.kernel c (v i.val)
  have hprod := @integral_fintype_prod_eq_prod ℝ _ S _ (fun _ => ℝ) f
    (fun _ => ⟨gaussianReal 0 1⟩) (fun _ => (inferInstance : SigmaFinite (gaussianReal 0 1)))
  have model : bumps (Reference.law b) (fun i => v i.val) (fun _ => c) =
      ∏ z ∈ S, normFactor c (v z) := by
    rw [Reference.law_of_orthonormal b ho,bumps,← prod_coe_sort]
    simp_rw [show ∀ t : ℝ, (c-t)^2 = (t-c)^2 from fun t => by ring]
    exact hprod
  have actual : bumps (PhaseLaw.law b) (fun i => v i.val) (fun _ => c) =
      𝔼 X, ∏ z ∈ S, Mixture.kernel c (v z) (amp a X z) := by
    rw [bumps,PhaseLaw.integral b _ (by fun_prop)]
    refine expect_congr rfl fun X _ => ?_
    rw [← prod_coe_sort S (fun z => Mixture.kernel c (v z) (amp a X z))]
    simp_rw [show ∀ t : ℝ, (c-t)^2 = (t-c)^2 from fun t => by ring]
    rfl
  rwa [model,actual] at h

def twice (v : ℝ≥0) (T : Finset (Site m)) (z : Site m) :=
  if z ∈ T then v/2 else v

theorem combined (a : Site m → Bit) (c : ℝ) (v : ℝ≥0) (S T : Finset (Site m)) (X : Tape m) :
    wt c v a S X * wt c v a T X = (normFactor c v)⁻¹ ^ (S.card + T.card) *
      ∏ z ∈ S ∪ T, Mixture.kernel c (twice v (S ∩ T) z) (amp a X z) := by
  let f := fun z => Mixture.kernel c v (amp a X z)
  have he : (S ∪ T) ∩ (S ∩ T) = S ∩ T :=
    inter_eq_right.mpr (inter_subset_left.trans subset_union_left)
  have hk (z) : Mixture.kernel c (twice v (S ∩ T) z) (amp a X z) =
      f z * (if z ∈ S ∩ T then f z else 1) := by
    unfold twice f
    split
    · simp only [Mixture.kernel,← Real.exp_add,NNReal.coe_div,NNReal.coe_ofNat]
      congr 1
      by_cases hv : (v:ℝ) = 0
      · simp [hv]
      · field_simp
        ring
    · simp
  simp_rw [hk]
  rw [prod_mul_distrib,prod_ite_mem,he,prod_union_inter]
  simp only [wt,bump,prod_div_distrib,prod_const,pow_add,inv_pow,f]
  ring

theorem combined_model (c : ℝ) (v : ℝ≥0) (S T : Finset (Site m)) :
    (normFactor c v)⁻¹ ^ (S.card + T.card) *
      (∏ z ∈ S ∪ T, normFactor c (twice v (S ∩ T) z)) = sec c v ^ (S ∩ T).card := by
  have hn := (normFactor_pos c v).ne'
  have he : (S ∪ T) ∩ (S ∩ T) = S ∩ T :=
    inter_eq_right.mpr (inter_subset_left.trans subset_union_left)
  have hk (z) : normFactor c (twice v (S ∩ T) z) =
      normFactor c v * (if z ∈ S ∩ T then normFactor c (v/2) / normFactor c v else 1) := by
    unfold twice
    split
    · rw [mul_div_cancel₀ _ hn]
    · simp
  simp_rw [hk]
  rw [prod_mul_distrib,prod_ite_mem,he,prod_const,prod_const,← card_union_add_card_inter,
    pow_add,sec,div_pow,div_pow,inv_pow,inv_pow,← pow_mul, mul_comm 2, pow_mul]
  have hx := pow_ne_zero (S ∪ T).card hn
  have hy := pow_ne_zero (S ∩ T).card hn
  field_simp
  ring

theorem compare (a : Site m → Bit) (c : ℝ) (v : ℝ≥0) (S T : Finset (Site m))
    (u : ℝ) (hu : 64 ≤ u) (hm : u^100 = m) (hd : ((S.card + T.card : ℕ):ℝ) ≤ u)
    (hv : 1/u ≤ (v:ℝ)/2) (hscale : Real.log (scale c v) ≤ u) :
    |(𝔼 X, wt c v a S X * wt c v a T X) - sec c v ^ (S ∩ T).card| ≤
      Real.exp (-(u^6)) := by
  have hp : 0 < u := by linarith
  have ht : 1 ≤ u := by linarith
  simp_rw [combined,← mul_expect]
  rw [← combined_model c v S T]
  apply raw_compare a c _ u hu hm ((Nat.cast_le.mpr (card_union_le S T)).trans hd)
  · intro z
    unfold twice
    split
    · simpa using hv
    · exact hv.trans (by linarith [(v.coe_nonneg)])
  · exact pow_nonneg (inv_nonneg.mpr (normFactor_pos _ _).le) _
  · refine (pow_le_pow_left₀ (inv_nonneg.mpr (normFactor_pos c v).le)
      ((le_max_left _ _).trans (le_max_right _ _) : (normFactor c v)⁻¹ ≤ scale c v) _).trans ?_
    have hs : 0 < scale c v := lt_of_lt_of_le zero_lt_one (scale_ge _ _)
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_pow,Real.log_exp]
    exact (mul_le_mul hd hscale (Real.log_nonneg (scale_ge _ _)) hp.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ ht (by decide))

end GP.Face
