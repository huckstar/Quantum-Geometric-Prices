import GeometricPriceLean.IQPPlateauAnalysisTransfer

/-! The test functions for the sampler. In the overlap, the square
can be clipped at any level above the bound on the tilt. -/

noncomputable section
namespace GP.Plateau
open scoped NNReal

variable {ι : Type} [Fintype ι] {f h : (ι → ℝ) → ℝ} {g : ℝ → ℝ}

theorem Nice.mul (hf : Nice f) (hh : Nice h) : Nice (fun x => f x * h x) := by
  obtain ⟨B,K,hB,hf,hl⟩ := hf
  obtain ⟨C,J,hC,hh,hm⟩ := hh
  refine ⟨B*C,⟨(K:ℝ)*C+B*J,by positivity⟩,mul_nonneg hB hC,fun x =>
    ⟨mul_nonneg (hf x).1 (hh x).1, mul_le_mul (hf x).2 (hh x).2 (hh x).1 hB⟩,?_⟩
  rw [lipschitzWith_iff_norm_sub_le] at hl hm ⊢
  simp only [Real.norm_eq_abs] at hl hm
  intro x y
  change ‖f x*h x - f y*h y‖ ≤ ((K:ℝ)*C+B*J)*‖x-y‖
  rw [Real.norm_eq_abs,show f x*h x-f y*h y = (f x-f y)*h x + f y*(h x-h y) by ring,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (hh x).1,mul_right_comm (K:ℝ)]
    exact mul_le_mul (hl x y) (hh x).2 (hh x).1 (by positivity)
  · rw [abs_mul,abs_of_nonneg (hf y).1,mul_assoc B]
    exact mul_le_mul (hf y).2 (hm x y) (abs_nonneg _) hB

theorem Nice.sq (hf : Nice f) : Nice (fun x => (f x)^2) := by
  simpa only [_root_.sq] using hf.mul hf

theorem Nice.min (hf : Nice f) (hh : Nice h) : Nice (fun x => min (f x) (h x)) := by
  obtain ⟨B,K,hB,hf,hl⟩ := hf
  obtain ⟨_,J,_,hh,hm⟩ := hh
  exact ⟨B,max K J,hB,fun x =>
    ⟨le_min (hf x).1 (hh x).1,(min_le_left _ _).trans (hf x).2⟩, hl.min hm⟩

theorem Tilt.nice_comp (hg : Tilt g) {K : ℝ≥0} (hf : LipschitzWith K f) :
    Nice (fun x => g (f x)) := by
  obtain ⟨L,hL,hb,hl⟩ := hg.2.2
  have hc : LipschitzWith ⟨L,hL.le⟩ g := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using hl
  exact ⟨L,_,hL.le,fun _ => ⟨(hg.1 _).le,hb _⟩,hc.comp hf⟩

theorem Tilt.nice_eval (hg : Tilt g) (i : ι) : Nice (fun x => g (x i)) :=
  hg.nice_comp (LipschitzWith.eval i)

theorem Tilt.nice_F (hg : Tilt g) (i : ι) : Nice (fun x => F g (x i)) := by
  obtain ⟨L,hL,hb,hl⟩ := hg.2.2
  have hc : LipschitzWith ⟨L,hL.le⟩ (F g) := by
    rw [lipschitzWith_iff_dist_le_mul]
    simpa only [Real.dist_eq] using hg.F_lip hL hl
  exact ⟨L,_,hL.le,fun _ => ⟨(hg.F_pos _).le,hg.F_le hb _⟩,hc.comp (LipschitzWith.eval i)⟩

theorem Tilt.nice_mix (hg : Tilt g) (i j : ι) :
    Nice (fun x => g (α*x i + x j/2)) := by
  apply hg.nice_comp (K := 2)
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  have h (k : ι) : |x k - y k| ≤ ‖x-y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-y) k
  simp only [Real.norm_eq_abs,NNReal.coe_ofNat]
  rw [show α*x i + x j/2 - (α*y i + y j/2) = α*(x i-y i) + (x j-y j)/2 by ring,
    two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos α_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) α_le).trans (h i)
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h j, norm_nonneg (x-y)]

theorem Tilt.nice_overlap (hg : Tilt g) (i : ι) :
    Nice (fun x => min ((x i)^2) (F g (x i))) := by
  obtain ⟨L,hL,hb⟩ := hg.F_bound
  let R := L+1
  have hp : 0 ≤ R := by unfold R; positivity
  have hb' (x : ℝ) : F g x ≤ R^2 := (hb x).trans (by unfold R; nlinarith)
  let q (x : ι → ℝ) := min |x i| R
  have hl : LipschitzWith 1 (fun x : ι → ℝ => |x i|) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    simp only [Real.norm_eq_abs,NNReal.coe_one,one_mul]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) i)
  have hq : Nice q := ⟨R,_,hp,fun _ =>
    ⟨le_min (abs_nonneg _) hp,min_le_right _ _⟩, hl.min (LipschitzWith.const R)⟩
  have he : (fun x : ι → ℝ => min ((x i)^2) (F g (x i))) =
      fun x => min ((q x)^2) (F g (x i)) := by
    funext x
    unfold q
    rcases le_total |x i| R with hh|hh
    · rw [min_eq_left hh,sq_abs]
    · have hs := (hb' (x i)).trans ((pow_le_pow_left₀ hp hh 2).trans_eq (sq_abs _))
      rw [min_eq_right hh,min_eq_right hs,min_eq_right (hb' _)]
  rw [he]
  exact hq.sq.min (hg.nice_F i)

end GP.Plateau
