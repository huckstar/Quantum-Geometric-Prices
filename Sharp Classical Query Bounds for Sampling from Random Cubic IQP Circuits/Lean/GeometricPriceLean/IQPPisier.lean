import GeometricPriceLean.IQPRotation

/-! Dimension-free Gaussian concentration via rotation of two independent copies. -/

noncomputable section
namespace GP.Pisier
open MeasureTheory ProbabilityTheory Real

variable {ι : Type} [Fintype ι]
abbrev Vec (ι : Type) := ι → ℝ
abbrev Copies (ι : Type) := Vec ι × Vec ι

def two (ι : Type) [Fintype ι] := (standard ι).prod (standard ι)

instance two_probability (ι : Type) [Fintype ι] : IsProbabilityMeasure (two ι) := by
  unfold two
  infer_instance

theorem exp_linear (a : Vec ι) :
    (∫ z, Real.exp (∑ i, a i * z i) ∂standard ι) = Real.exp ((∑ i, a i ^ 2)/2) := by
  have he (i : ι) : (∫ x, Real.exp (a i * x) ∂gaussianReal 0 1) = Real.exp ((a i)^2 / 2) := by
    simpa [mgf] using
      (mgf_gaussianReal (μ := 0) (v := 1) (p := gaussianReal 0 1) (X := id)
        Measure.map_id (a i))
  simp_rw [Real.exp_sum]
  unfold standard
  have heq := @integral_fintype_prod_eq_prod ℝ _ ι _ (fun _ => ℝ) (fun i x => Real.exp (a i * x))
    (fun _ => {volume := gaussianReal 0 1}) (fun _ => inferInstanceAs (SigmaFinite
      (gaussianReal 0 1)))
  refine Eq.trans heq ?_
  simp_rw [he, ← Real.exp_sum, ← Finset.sum_div]


def slope (g : Vec ι → Vec ι) (c : ℝ) (z : Copies ι) :=
  ∑ i, (c*g z.1 i)*z.2 i

def tilted (g : Vec ι → Vec ι) (c : ℝ) (z : Copies ι) :=
  Real.exp (slope g c z)

variable {g : Vec ι → Vec ι} {B : ℝ}

theorem tilted_continuous (hg : Continuous g) (c : ℝ) :
    Continuous (tilted g c) := by unfold tilted slope; fun_prop

theorem conditional_mgf (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) (c : ℝ) (x : Vec ι) :
    (∫ y, tilted g c (x,y) ∂standard ι) ≤ Real.exp (c^2*B/2) := by
  unfold tilted slope
  simp only [exp_linear (fun i => c * g x i), mul_pow, ← Finset.mul_sum]
  exact Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x) (sq_nonneg c)) zero_le_two)

theorem tilted_int (hg : Continuous g) (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) (c : ℝ) :
    Integrable (tilted g c) (two ι) := by
  unfold two
  have hc := (tilted_continuous hg c).stronglyMeasurable
  rw [integrable_prod_iff hc.aestronglyMeasurable]
  constructor
  · apply ae_of_all
    intro x
    by_contra hn
    have h0 := integral_undef hn
    unfold tilted slope at h0
    rw [exp_linear (fun i => c * g x i)] at h0
    exact (Real.exp_pos _).ne' h0
  · apply (integrable_const (Real.exp (c^2*B/2))).mono'
      hc.norm.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro x
    have hpos (y : Vec ι) : 0 ≤ tilted g c (x,y) := (Real.exp_pos _).le
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
    exact conditional_mgf hb c x

theorem tilted_bound (hg : Continuous g) (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) (c : ℝ) :
    (∫ z, tilted g c z ∂two ι) ≤ Real.exp (c^2*B/2) := by
  have hi := tilted_int hg hb c
  unfold two at hi ⊢
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const _) (conditional_mgf hb c)).trans_eq ?_
  simp

/-- Jensen for the exponential from its supporting line at the mean. -/
theorem exp_mean {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hi : Integrable f μ)
    (he : Integrable (fun z => Real.exp (f z)) μ) :
    Real.exp (∫ z, f z ∂μ) ≤ ∫ z, Real.exp (f z) ∂μ := by
  let m := ∫ z, f z ∂μ
  have hb (z : α) : Real.exp m * (f z-m+1) ≤ Real.exp (f z) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos m).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  have h := integral_mono (((hi.sub (integrable_const m)).add
    (integrable_const 1)).const_mul (Real.exp m)) he hb
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (hi.sub (integrable_const _)) (integrable_const _)] at h
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi (integrable_const _)] at h
  simpa [m] using h

def time : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance time_probability : IsProbabilityMeasure time where
  measure_univ := by simp [time, Real.volume_Ioc]

def path (t : ℝ) (z : Copies ι) := rotate (t*(π/2)) z

theorem path_derivative (t : ℝ) (z : Copies ι) :
    HasDerivAt (fun s => (path s z).1) ((π/2) • (path t z).2) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hd := (hasDerivAt_id' t).mul_const (π/2)
  have h := (hd.cos.mul_const (z.1 i)).add (hd.sin.mul_const (z.2 i))
  simp only [path,rotate, Pi.smul_apply,smul_eq_mul]
  convert h using 1
  ring

def derivative (f : Vec ι → ℝ) (g : Vec ι → Vec ι) : Prop :=
  ∀ x, ∃ L : Vec ι →L[ℝ] ℝ, HasFDerivAt f L x ∧ ∀ v, L v = ∑ i, g x i * v i

variable {f : Vec ι → ℝ}

theorem path_change (hg : Continuous g) (hd : derivative f g) (a : ℝ) (z : Copies ι) :
    (∫ t, slope g (a*(π/2)) (path t z) ∂time) = a * (f z.2 - f z.1) := by
  have h (t : ℝ) : HasDerivAt (fun s => a * f (path s z).1)
      (slope g (a*(π/2)) (path t z)) t := by
    obtain ⟨L,hL,he⟩ := hd (path t z).1
    have h' := (hL.comp_hasDerivAt t (path_derivative t z)).const_mul a
    rw [he] at h'
    convert h' using 1
    rw [slope, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hc : Continuous (fun t => slope g (a*(π/2)) (path t z)) := by
    unfold slope path rotate
    fun_prop
  rw [time, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable _ _)]
  simp [path,rotate,mul_sub]

theorem along_path (hg : Continuous g) (hd : derivative f g) (a : ℝ) (z : Copies ι) :
    Real.exp (a * (f z.2 - f z.1)) ≤ ∫ t, tilted g (a*(π/2)) (path t z) ∂time := by
  rw [← path_change hg hd a z]
  have hc : Continuous (fun t => slope g (a*(π/2)) (path t z)) := by
    unfold slope path rotate
    fun_prop
  exact exp_mean (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((Real.continuous_exp.comp hc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)


private theorem integrate_bound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : α × β → ℝ} {C : ℝ} (hc : StronglyMeasurable u)
    (hp : ∀ z, 0 ≤ u z)
    (hi : ∀ x, Integrable (fun y => u (x,y)) ν)
    (hb : ∀ x, (∫ y, u (x,y) ∂ν) ≤ C) :
    Integrable u (μ.prod ν) ∧ (∫ z, u z ∂μ.prod ν) ≤ C := by
  have ht : Integrable u (μ.prod ν) := by
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    refine ⟨ae_of_all _ hi, (integrable_const C).mono'
      hc.norm.integral_prod_right'.aestronglyMeasurable (ae_of_all _ ?_)⟩
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hp _)]
    exact hb x
  refine ⟨ht,?_⟩
  rw [integral_prod _ ht]
  refine (integral_mono ht.integral_prod_left (integrable_const _) hb).trans_eq ?_
  simp

variable (rot : ∀ t : ℝ, MeasurePreserving (path (ι := ι) t) (two ι) (two ι))

include rot in
theorem averaged_bound (hg : Continuous g) (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) (c : ℝ) :
    Integrable (fun z => ∫ t, tilted g c (path t z) ∂time) (two ι) ∧
    (∫ z, ∫ t, tilted g c (path t z) ∂time ∂two ι) ≤ Real.exp (c^2*B/2) := by
  let u := fun x : ℝ × Copies ι => tilted g c (path x.1 x.2)
  have hc : Continuous u := by unfold u path rotate tilted slope; fun_prop
  have hi (t : ℝ) : Integrable (fun z => u (t,z)) (two ι) :=
    ((rot t).integrable_comp (tilted_continuous hg c).aestronglyMeasurable).mpr
      (tilted_int hg hb c)
  have ht (t : ℝ) : (∫ z, u (t,z) ∂two ι) ≤ Real.exp (c^2*B/2) := by
    unfold u
    rw [← integral_map (rot t).measurable.aemeasurable
      (tilted_continuous hg c).aestronglyMeasurable, (rot t).map_eq]
    exact tilted_bound hg hb c
  obtain ⟨h1,h2⟩ := integrate_bound (μ := time) hc.stronglyMeasurable
    (fun z => (Real.exp_pos _).le) hi ht
  rw [integral_prod_symm _ h1] at h2
  exact ⟨h1.integral_prod_right, h2⟩

def difference (f : Vec ι → ℝ) (a : ℝ) (z : Copies ι) :=
  Real.exp (a * (f z.2 - f z.1))

include rot in
theorem difference_bound (hf : Continuous f) (hg : Continuous g) (hd : derivative f g)
    (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) (a : ℝ) :
    Integrable (difference f a) (two ι) ∧
    (∫ z, difference f a z ∂two ι) ≤ Real.exp ((a*(π/2))^2*B/2) := by
  have hc : Continuous (difference f a) := by unfold difference; fun_prop
  obtain ⟨h1,h2⟩ := averaged_bound rot hg hb (a*(π/2))
  have hi : Integrable (difference f a) (two ι) := by
    refine h1.mono' hc.aestronglyMeasurable (ae_of_all _ ?_)
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ difference f a z from (Real.exp_pos _).le)]
    exact along_path hg hd a z
  exact ⟨hi,(integral_mono hi h1 (along_path hg hd a)).trans h2⟩


include rot in
theorem test_integrable (hf : Continuous f) (hg : Continuous g) (hd : derivative f g)
    (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) : Integrable f (standard ι) := by
  have h1 := (difference_bound rot hf hg hd hb 1).1
  have h2 := (difference_bound rot hf hg hd hb (-1)).1
  unfold two at h1 h2
  obtain ⟨x,hx⟩ := (h1.add h2).prod_right_ae.exists
  have h₀ : Integrable (fun y => f y - f x) (standard ι) := by
    refine hx.mono' (hf.sub continuous_const).aestronglyMeasurable (ae_of_all _ ?_)
    intro y
    simp only [Real.norm_eq_abs,Pi.add_apply, difference,one_mul,neg_one_mul]
    rw [abs_le]
    constructor <;> linarith only [Real.add_one_le_exp (f y-f x),
      Real.add_one_le_exp (-(f y-f x)),Real.exp_pos (f y-f x),Real.exp_pos (-(f y-f x))]
  convert h₀.add (integrable_const (f x)) using 1
  ext y
  simp

def centered (f : Vec ι → ℝ) (x : Vec ι) := f x - ∫ y, f y ∂standard ι

include rot in
theorem centered_mgf (hf : Continuous f) (hg : Continuous g) (hd : derivative f g)
    (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) (a : ℝ) :
    Integrable (fun y => Real.exp (a * centered f y)) (standard ι) ∧
    mgf (centered f) (standard ι) a ≤ Real.exp ((a*(π/2))^2*B/2) := by
  have hi := test_integrable rot hf hg hd hb
  obtain ⟨h₁,h₂⟩ := difference_bound rot hf hg hd hb a
  unfold two at h₁ h₂
  rw [integral_prod_symm _ h₁] at h₂
  have hm : ∀ᵐ y ∂standard ι, Real.exp (a * centered f y) ≤
      ∫ x, difference f a (x,y) ∂standard ι := by
    filter_upwards [h₁.prod_left_ae] with y hy
    have h := exp_mean (((integrable_const (f y)).sub hi).const_mul a) hy
    simp only [Pi.sub_apply, integral_const_mul,
      integral_sub (integrable_const _) hi, integral_const,measureReal_univ_eq_one,one_smul] at h
    exact h
  have hc : Continuous (fun y => Real.exp (a * centered f y)) := by unfold centered; fun_prop
  have he : Integrable (fun y => Real.exp (a * centered f y)) (standard ι) := by
    refine h₁.integral_prod_right.mono' hc.aestronglyMeasurable ?_
    filter_upwards [hm] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    exact hy
  exact ⟨he,(integral_mono_ae he h₁.integral_prod_right hm).trans h₂⟩

include rot in
theorem concentration_of_rotation (hf : Continuous f) (hg : Continuous g) (hd : derivative f g)
    (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) (hB : 0 < B) {η : ℝ} (hη : 0 ≤ η) :
    (standard ι).real {z | η ≤ |centered f z|} ≤
      2 * Real.exp (-(2*η^2)/(π^2 * B)) := by
  let a := 4 * η / (π^2 * B)
  have ha : 0 ≤ a := by unfold a; positivity
  have h₁ := centered_mgf rot hf hg hd hb a
  have h₂ := centered_mgf rot hf hg hd hb (-a)
  have hr := (measure_ge_le_exp_mul_mgf η ha h₁.1).trans
    (mul_le_mul_of_nonneg_left h₁.2 (Real.exp_pos _).le)
  have hl := (measure_le_le_exp_mul_mgf (-η) (neg_nonpos.mpr ha) h₂.1).trans
    (mul_le_mul_of_nonneg_left h₂.2 (Real.exp_pos _).le)
  have hsub : {z | η ≤ |centered f z|} ⊆
      {z | η ≤ centered f z} ∪ {z | centered f z ≤ -η} := by
    intro z hz
    change η ≤ |centered f z| at hz
    rcases le_abs.mp hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (by change centered f z ≤ -η; linarith only [hz])
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hr hl).trans_eq ?_))
  have hp := Real.pi_pos
  have he : -a * η + (a * (π/2)) ^ 2 * B / 2 = -(2*η^2)/(π^2 * B) := by
    unfold a
    field_simp
    ring
  rw [← Real.exp_add, ← Real.exp_add, he,neg_neg,mul_neg,← neg_mul a η,neg_mul a (π/2),neg_sq,he,← two_mul]

/-- Pisier's dimension-free inequality. If the squared Euclidean norm
of the gradient is bounded by B, the same tail bound holds for all
dimensions. The distribution is the actual product of standard Gaussian
measures. Integrability follows from the derivative assumptions. -/
theorem concentration (hf : Continuous f) (hg : Continuous g) (hd : derivative f g)
    (hb : ∀ x, ∑ i, g x i ^ 2 ≤ B) (hB : 0 < B) {η : ℝ} (hη : 0 ≤ η) :
    (standard ι).real {z | η ≤ |f z - ∫ x, f x ∂standard ι|} ≤
      2 * Real.exp (-(2*η^2)/(π^2 * B)) :=
  concentration_of_rotation (fun t => rotate_preserves (t*(π/2))) hf hg hd hb hB hη

end GP.Pisier
