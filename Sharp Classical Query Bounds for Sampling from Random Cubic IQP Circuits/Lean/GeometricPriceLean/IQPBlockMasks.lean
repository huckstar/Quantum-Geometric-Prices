import GeometricPriceLean.IQPFaceTransfer

/-! Choose one coordinate independently from each of k disjoint blocks of size d.
The moment generating function for the number of collisions controls even
the rare nearly identical masks. -/
noncomputable section
namespace GP.Block
open GP.Cubic GP.Paths GP.Face Finset Real
open scoped BigOperators Classical

variable {k d m : ℕ}

abbrev Mask (k d : ℕ) := Fin k → Fin d

def block (e : (Fin k × Fin d) ↪ Fin m) (i : Mask k d) :=
  univ.image fun x => e (x,i x)

theorem card (e : (Fin k × Fin d) ↪ Fin m) (i : Mask k d) :
    (block e i).card = k := by
  have hi : Function.Injective (fun x => e (x,i x)) :=
    fun _ _ h => congrArg Prod.fst (e.injective h)
  rw [block,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

def hits (i j : Mask k d) := (univ.filter (fun x => i x = j x)).card

theorem hit_count (e : (Fin k × Fin d) ↪ Fin m) (i j : Mask k d) :
    (block e i ∩ block e j).card = hits i j := by
  let f := fun x => e (x,i x)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst (e.injective h)
  have h : block e i ∩ block e j = (univ.filter (fun x => i x = j x)).image f := by
    ext a
    simp only [block,mem_inter,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨x,rfl⟩,y,hy⟩
      have he := e.injective hy
      obtain rfl : y = x := congrArg Prod.fst he
      exact ⟨_,(congrArg Prod.snd he).symm,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,rfl⟩,x,by unfold f; rw [hx]⟩
  rw [h,card_image_of_injective _ hi]
  rfl

theorem hits_le (i j : Mask k d) : hits i j ≤ k := by
  simpa using (card_filter_le (s := univ) (p := fun x => i x = j x))

theorem moment (i : Mask k d) (t : ℝ) :
    (𝔼 j : Mask k d, t ^ hits i j) = ((t - 1 + d) / d)^k := by
  let f (x : Fin k) (y : Fin d) := if i x = y then t else 1
  have hf (j : Mask k d) : ∏ x, f x (j x) = t ^ hits i j := by
    unfold f hits
    rw [prod_ite (fun _ => t) (fun _ => 1),prod_const,prod_const,one_pow,mul_one]
  have hg (x : Fin k) : ∑ y, f x y = t - 1 + d := by
    have h (y) : f x y = (if i x = y then t - 1 else 0) + 1 := by
      unfold f
      split <;> ring
    simp_rw [h,sum_add_distrib]
    simp
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [← hf]
  rw [← Fintype.prod_sum f]
  simp_rw [hg,prod_const,card_univ,Fintype.card_fin]
  simp [Mask,Fintype.card_fun,div_pow]

theorem mgf [NeZero d] (i : Mask k d) (u : ℝ) (hu : 1 ≤ u)
    (hk : (k:ℝ) ≤ u) (hd : u^3 ≤ d) :
    (𝔼 j : Mask k d, (u^2) ^ hits i j) ≤ exp 1 := by
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have ht : 1 ≤ u^2 := one_le_pow₀ hu
  rw [moment]
  refine (pow_le_pow_left₀ (div_nonneg (by linarith : (0:ℝ) ≤ u^2-1+d) hp.le)
    (show (u^2-1+d)/d ≤ exp (u^2 / d) from ?_) k).trans ?_
  · refine le_trans ?_ (add_one_le_exp (u^2 / d))
    rw [add_div,div_self hp.ne']
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) hp.le) le_rfl
  · rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    rw [← mul_div_assoc,div_le_iff₀ hp,one_mul]
    exact (mul_le_mul_of_nonneg_right hk (sq_nonneg u)).trans (by convert hd using 1; ring)


theorem double_ratio (j k : ℕ) (hj : 0 < j) (hk : j ≤ k) :
    k * 2^j ≤ j * 2^k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [pow_succ,← mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)

theorem power_bound (j k : ℕ) (hj : 0 < j) (hk : j ≤ k) {A u : ℝ}
    (ha : 1 ≤ A) (hu : 1 ≤ u) (h : 2^k * log A ≤ (k:ℝ)*log u) :
    A^(2^j : ℕ) ≤ u^j := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_pow]
  push_cast
  have hx : (k:ℝ)*2^j ≤ (j:ℝ)*2^k := by exact_mod_cast double_ratio j k hj hk
  have hp : 0 < (k:ℝ) := by exact_mod_cast (hj.trans_le hk)
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, mul_left_comm (k:ℝ) (j:ℝ)]
  exact (mul_le_mul_of_nonneg_right hx (log_nonneg ha)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by positivity))

def overlap (A : ℝ) (i j : Mask k d) :=
  if hits i j = 0 then 0 else A ^ (2 ^ hits i j : ℕ)

theorem overlap_bound [NeZero d] (i : Mask k d) {A u : ℝ} (ha : 1 ≤ A) (hu : 1 ≤ u)
    (hk : (k:ℝ) ≤ u) (hd : u^3 ≤ d) (h : 2^k * log A ≤ (k:ℝ)*log u) :
    (𝔼 j : Mask k d, overlap A i j) ≤ exp 1 / u := by
  have hp : 0 < u := by linarith
  rw [le_div_iff₀ hp,expect_mul]
  refine le_trans ?_ (mgf i u hu hk hd)
  apply expect_le_expect
  intro j _
  unfold overlap
  split
  · rw [zero_mul]; positivity
  · rename_i hn
    have hj := Nat.pos_of_ne_zero hn
    refine (mul_le_mul_of_nonneg_right (power_bound _ _ hj (hits_le i j) ha hu h) hp.le).trans ?_
    rw [← pow_succ,← pow_mul]
    exact pow_le_pow_right₀ hu (by omega)

theorem label_bound {A u : ℝ} (ha : 1 ≤ A) (hu : 2 ≤ u) (hd : u^3 ≤ d)
    (hkd : k*d ≤ m) (hk : 0 < k) (h : 2^k * log A ≤ (k:ℝ)*log u) :
    (2:ℝ)^k * A^(2^k:ℕ) / (2:ℝ)^m ≤ 1/u := by
  have hp : 1 ≤ u := by linarith
  have hx : 2*u^2 ≤ (2:ℝ)^d := by
    have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg u)
    rw [← pow_succ'] at hh
    exact (hh.trans hd).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he := power_bound k k hk le_rfl ha hp h
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
    (le_self_pow₀ hp hk.ne') (by positivity) (by positivity)).trans ?_
  rw [mul_assoc,← mul_pow,← mul_pow,← sq]
  exact (pow_le_pow_left₀ (by positivity) hx k).trans
    (by rw [← pow_mul,mul_comm d]; exact pow_le_pow_right₀ (by norm_num) hkd)

end GP.Block
