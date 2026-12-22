import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Shape of the eight-interval Gaussian witness

The primitive f is unnormalized, with derivative exp(-x²/2).
The shifted score uses the scale 2 appropriate to variance 1/4.
We prove evenness, monotonicity beyond the last endpoint, and
a uniform lower bound on the second derivative. These facts support
the passage from the finite grid to arbitrary real shifts.
-/

noncomputable section

namespace GP.Shape

def seg (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  f (2 * (b - t)) - f (2 * (a - t))

def band (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  seg f a b t + seg f (-b) (-a) t

def bands (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  band f 0.440 1.271 t + band f 1.559 2.240 t +
  band f 2.508 3.189 t + band f 3.476 4.252 t

def density (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2)

def slope (x : ℝ) : ℝ := -x * density x

section Derivatives

variable {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)

include hf

theorem endpoint_deriv (a t : ℝ) :
    HasDerivAt (fun s => f (2 * (a - s))) (f' (2 * (a - t)) * (-2)) t := by
  have h : HasDerivAt (fun s : ℝ => 2 * (a - s)) (-2) t :=
    (((hasDerivAt_id' t).const_sub a).const_mul 2).congr_deriv (by ring)
  exact (hf _).comp t h

theorem seg_deriv (a b t : ℝ) :
    HasDerivAt (seg f a b) (seg f' a b t * (-2)) t := by
  exact ((endpoint_deriv hf b t).sub (endpoint_deriv hf a t)).congr_deriv
    (by rw [seg, sub_mul])

theorem band_deriv (a b t : ℝ) :
    HasDerivAt (band f a b) (band f' a b t * (-2)) t := by
  exact ((seg_deriv hf a b t).add (seg_deriv hf (-b) (-a) t)).congr_deriv
    (by rw [band, add_mul])

theorem bands_deriv (t : ℝ) :
    HasDerivAt (bands f) (bands f' t * (-2)) t := by
  exact ((((band_deriv hf 0.440 1.271 t).add
    (band_deriv hf 1.559 2.240 t)).add
    (band_deriv hf 2.508 3.189 t)).add
    (band_deriv hf 3.476 4.252 t)).congr_deriv (by simp only [bands, add_mul])

end Derivatives

theorem density_deriv (x : ℝ) : HasDerivAt density (slope x) x := by
  apply ((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).congr_deriv
  unfold slope density
  norm_num
  ring

theorem slope_deriv (x : ℝ) : HasDerivAt slope ((x ^ 2 - 1) * density x) x := by
  apply ((hasDerivAt_id' x).neg.mul (density_deriv x)).congr_deriv
  unfold slope
  ring

section Reflection

theorem band_even (f : ℝ → ℝ) (ho : ∀ x, f (-x) = -f x) (a b t : ℝ) :
    band f a b (-t) = band f a b t := by
  have h (x : ℝ) : f (2 * (x - -t)) = -f (2 * (-x - t)) := by
    rw [show 2 * (x - -t) = -(2 * (-x - t)) by ring, ho]
  unfold band seg
  rw [h b, h a, h (-a), h (-b), neg_neg, neg_neg]
  ring

theorem bands_even (f : ℝ → ℝ) (ho : ∀ x, f (-x) = -f x) (t : ℝ) :
    bands f (-t) = bands f t := by
  simp only [bands, band_even f ho]

/-- On the far right, each translated interval lies in the increasing
half of the Gaussian density, hence its endpoint difference is nonnegative. -/
theorem seg_density_nonneg {a b t : ℝ} (hab : a ≤ b) (ht : b ≤ t) :
    0 ≤ seg density a b t := by
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  have h : (-(2 * (b - t))) ^ 2 ≤ (-(2 * (a - t))) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  rw [neg_sq, neg_sq] at h
  linarith

theorem band_density_nonneg {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ t) :
    0 ≤ band density a b t :=
  add_nonneg (seg_density_nonneg hab ht)
    (seg_density_nonneg (neg_le_neg hab) (by linarith))

theorem bands_tail (f : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (Real.exp (-(x^2)/2)) x) :
    AntitoneOn (bands f) (Set.Ici 4.252) := by
  have hd : ∀ t, HasDerivAt (bands f) (bands density t * (-2)) t :=
    bands_deriv (f' := density) hf
  have hdiff : Differentiable ℝ (bands f) := fun t => (hd t).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    hdiff.continuous.continuousOn hdiff.differentiableOn
  intro t ht
  have h : (4.252 : ℝ) ≤ t := interior_subset ht
  rw [(hd t).deriv]
  apply mul_nonpos_of_nonneg_of_nonpos _ (by norm_num)
  unfold bands
  exact add_nonneg (add_nonneg (add_nonneg
    (band_density_nonneg (by norm_num) (by norm_num) (by linarith))
    (band_density_nonneg (by norm_num) (by norm_num) (by linarith)))
    (band_density_nonneg (by norm_num) (by norm_num) (by linarith)))
    (band_density_nonneg (by norm_num) (by norm_num) h)

/-- It suffices to check the window covered by the 427 grid points. -/
theorem bands_clip (f : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (Real.exp (-(x^2)/2)) x)
    (ho : ∀ x, f (-x) = -f x) (t : ℝ) :
    bands f t ≤ bands f (min |t| 4.26) := by
  have he : bands f t = bands f |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, bands_even f ho]
  rw [he]
  rcases le_total |t| 4.26 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact bands_tail f hf (by norm_num) (by change 4.252 ≤ |t|; linarith) h

end Reflection

section Curvature

theorem band_nonneg {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    0 ≤ band f a b t := by
  unfold band seg
  exact add_nonneg (sub_nonneg.mpr (hf (by linarith))) (sub_nonneg.mpr (hf (by linarith)))

theorem bands_nonneg {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) : 0 ≤ bands f t :=
  add_nonneg (add_nonneg (add_nonneg
    (band_nonneg hf (by norm_num) t)
    (band_nonneg hf (by norm_num) t))
    (band_nonneg hf (by norm_num) t))
    (band_nonneg hf (by norm_num) t)

/-- Telescope the eight ordered disjoint increments. Their sum cannot
exceed the increment across the two extreme endpoints. -/
theorem bands_le_four (f : ℝ → ℝ) (hf : Monotone f)
    (hb : ∀ x, |f x| ≤ 2) (t : ℝ) : bands f t ≤ 4 := by
  have h (a b : ℝ) (h : a ≤ b) : f (2 * (a-t)) ≤ f (2 * (b-t)) := hf (by linarith)
  have lo := (abs_le.mp (hb (2 * (-4.252-t)))).1
  have hi := (abs_le.mp (hb (2 * (4.252-t)))).2
  unfold bands band seg
  linarith only [lo, hi,
    h (-3.476) (-3.189) (by norm_num), h (-2.508) (-2.240) (by norm_num),
    h (-1.559) (-1.271) (by norm_num), h (-0.440) 0.440 (by norm_num),
    h 1.271 1.559 (by norm_num), h 2.240 2.508 (by norm_num),
    h 3.189 3.476 (by norm_num)]

theorem bands_add (f g : ℝ → ℝ) (t : ℝ) :
    bands (fun x => f x + g x) t = bands f t + bands g t := by
  unfold bands band seg
  ring

/-- The derivative of f + f'' is x² exp(-x²/2), hence every increment
of this function is nonnegative. -/
theorem compensated_monotone (f : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (Real.exp (-(x^2)/2)) x) :
    Monotone (fun x => f x + slope x) := by
  have d (x : ℝ) : HasDerivAt (fun z => f z + slope z) (x ^ 2 * density x) x := by
    apply ((hf x).add (slope_deriv x)).congr_deriv
    unfold density
    ring
  apply monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
  intro x
  rw [(d x).deriv]
  exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- The scale 2 in the arguments gives q'' ≥ -4q. -/
theorem curvature_by_mass (f : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (Real.exp (-(x^2)/2)) x) (t : ℝ) :
    -4 * bands f t ≤ bands slope t * (-2) * (-2) := by
  have h := bands_nonneg (compensated_monotone f hf) t
  rw [bands_add] at h
  linarith

/-- Uniform lower bound for the unnormalized witness. -/
theorem bands_curvature (f : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (Real.exp (-(x^2)/2)) x) (hb : ∀ x, |f x| ≤ 2) :
    ∃ q' q'' : ℝ → ℝ, (∀ x, HasDerivAt (bands f) (q' x) x) ∧
      (∀ x, HasDerivAt q' (q'' x) x) ∧ (∀ x, -16 ≤ q'' x) := by
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (hf x).differentiableAt)
    intro x
    rw [(hf x).deriv]
    exact (Real.exp_pos _).le
  refine ⟨fun x => bands density x * (-2), fun x => bands slope x * (-2) * (-2),
    bands_deriv (f' := density) hf, fun x => (bands_deriv density_deriv x).mul_const (-2), ?_⟩
  intro x
  exact le_trans (by linarith only [bands_le_four f hm hb x]) (curvature_by_mass f hf x)

end Curvature

/-- An elementary bound avoiding a separate evaluation of the Gaussian
integral. Up to 1, f grows at rate at most one. Above 1 the function
f + density is decreasing. Oddness handles negative arguments. -/
theorem primitive_bound (f : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (Real.exp (-(x^2)/2)) x)
    (ho : ∀ x, f (-x) = -f x) (x : ℝ) : |f x| ≤ 2 := by
  have hf₀ : f 0 = 0 := by
    have h := ho 0
    rw [neg_zero] at h
    linarith
  have hρ (y : ℝ) : density y ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    linarith only [sq_nonneg y]
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y => (hf y).differentiableAt)
    intro y
    rw [(hf y).deriv]
    exact (Real.exp_pos _).le
  have hd (y : ℝ) : HasDerivAt (fun z => z - f z) (1 - density y) y :=
    (hasDerivAt_id' y).sub (hf y)
  have hlin : Monotone (fun z => z - f z) := by
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    exact sub_nonneg.mpr (hρ y)
  have hsmall (y : ℝ) (hy : 0 ≤ y) : f y ≤ y := by
    have h := hlin hy
    change 0 - f 0 ≤ y - f y at h
    linarith only [hf₀, h]
  have d (y : ℝ) :
      HasDerivAt (fun z => f z + density z) ((1-y) * density y) y := by
    apply ((hf y).add (density_deriv y)).congr_deriv
    unfold slope density
    ring
  have htail : AntitoneOn (fun z => f z + density z) (Set.Ici 1) := by
    have hdiff : Differentiable ℝ (fun z => f z + density z) :=
      fun y => (d y).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro y hy
    have hy' : 1 ≤ y := interior_subset hy
    rw [(d y).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy') (Real.exp_pos _).le
  have hpos (y : ℝ) (hy : 0 ≤ y) : |f y| ≤ 2 := by
    rw [abs_of_nonneg (hf₀ ▸ hm hy : 0 ≤ f y)]
    rcases le_total y 1 with h | h
    · linarith only [h, hsmall y hy]
    · have h' : f y + density y ≤ f 1 + density 1 := htail Set.left_mem_Ici (Set.mem_Ici.mpr h) h
      linarith only [h', hsmall 1 zero_le_one, hρ 1, show 0 < density y from Real.exp_pos _]
  rcases le_total 0 x with h | h
  · exact hpos x h
  · simpa only [ho, abs_neg] using hpos (-x) (neg_nonneg.mpr h)

end GP.Shape
