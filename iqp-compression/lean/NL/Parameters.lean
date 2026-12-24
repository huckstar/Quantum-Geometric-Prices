import NL.Moment

/-!
# A feasible parameter choice at every sufficiently large wire count

Choose k as the largest integer with 250 k³ ≤ m. The two control banks
have size 4200 k² each. Cubing the overhead bound keeps all inequalities
in natural numbers.
-/
namespace GP.Nonlinear.Parameters

private theorem linear_pow (i : ℕ) (hi : 16 ≤ i) : 128*(i+1) ≤ 2^i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i _ ih => rw [pow_succ]; omega

theorem size_bound (m : ℕ) (hm : 2048 ≤ m) : 10000*(m+1)^64 ≤ 2^m := by
  have h : m+1 ≤ 2^(m/128) :=
    (show m+1 ≤ 128*(m/128+1) by omega).trans (linear_pow (m/128) (by omega))
  calc
    _ ≤ 2^14 * (2^(m/128))^64 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h 64)
    _ = 2 ^ (14 + m/128*64) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem cube_window (m : ℕ) (hm : 250*100000^3 ≤ m) :
    ∃ k : ℕ, 100000 ≤ k ∧ 250*k^3 ≤ m ∧ m ≤ 260*k^3 := by
  have hex : ∃ t : ℕ, m < 250*t^3 := by
    refine ⟨m+1, ?_⟩
    have h := Nat.le_self_pow (show 3 ≠ 0 by decide) (m+1)
    omega
  let k := Nat.find hex - 1
  have hk : Nat.find hex = k+1 := by
    have h : 0 < Nat.find hex := by
      by_contra! hf
      have e : Nat.find hex = 0 := by omega
      have hm' := Nat.find_spec hex
      rw [e] at hm'
      exact (by simp at hm')
    exact (Nat.sub_add_cancel h).symm
  have hl : 250*k^3 ≤ m := Nat.le_of_not_lt (Nat.find_min hex (show k < Nat.find hex by omega))
  have hu : m < 250*(k+1)^3 := hk ▸ Nat.find_spec hex
  have hg : 100000 ≤ k := by
    by_contra! h
    have ht := Nat.mul_le_mul_left 250 (Nat.pow_le_pow_left (show k+1 ≤ 100000 by omega) 3)
    exact (Nat.not_lt_of_le (ht.trans hm)) hu
  refine ⟨k, hg, hl, hu.le.trans ?_⟩
  have h1 : 1 ≤ k := by omega
  have h2 := Nat.mul_le_mul_right k hg
  have h3 := Nat.mul_le_mul_right (k^2) hg
  linarith only [h1,h2,h3]

private theorem budget (n k : ℕ) (hk : 100000 ≤ k) (hn : n ≤ 260*k^3)
    (hb : 4000*(4200*k^2) ≤ n) :
    Moment.Budget n (4200*k^2) (2*k^2) (36*k^4) := by
  have h1 : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : k^2 ≤ k^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 := Nat.mul_le_mul_right (k^3) hk
  have h23 := Nat.mul_le_mul_right (k^2) hk
  have hd := Nat.mul_le_mul_right (k^2) (Nat.div_mul_le_self (99*(2*k^2)) 100)
  refine ⟨even_two_mul _, hb, by omega, ?_, ?_⟩
  · linarith only [hn,hd,h1,h2,h3,h23]
  · linarith only [hn,h1,h2,h3]

private theorem cutoff (k : ℕ) (hk : 100000 ≤ k) :
    (4200*k^2)*(2*k^2)+5*(2*k^2)^2+8 ≤ 60*(4200*k^2)*(2*k^2) := by
  have h1 : 1 ≤ k^4 := Nat.one_le_pow _ _ (by omega)
  linarith only [h1]

private theorem amplify (n k : ℕ) (hk : 100000 ≤ k)
    (hn : n+2*(4200*k^2) ≤ 260*k^3) :
    n+2*(1+(n+2*(4200*k^2))+(n+2*(4200*k^2))^2)+(4200*k^2)*(4000*k^2)+8 ≤
      (36*k^4)*(4000*k^2) := by
  have hl : 1 ≤ k^3 := Nat.one_le_pow _ _ (by omega)
  have hu : k^3 ≤ k^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hm := Nat.mul_le_mul_right (k^4) (Nat.pow_le_pow_left hk 2)
  have hs := Nat.pow_le_pow_left hn 2
  have ha : n ≤ n+2*(4200*k^2) := Nat.le_add_right _ _
  linarith only [hn,hl,hu,hm,hs,ha]

private theorem overhead (n p m k : ℕ) (hp : p=4200*k^2) (he : n+2*p=m)
    (hk : 100000 ≤ k) (hl : 250*k^3 ≤ m) :
    (2*p*(n+2*p)^2 + (n^2+200*p*n^2+12*n+12*n^2) + 7)^3 ≤ 22000^3*m^8 := by
  have hn : n ≤ m := by omega
  have hz : 1 ≤ m := by
    have ht : 1 ≤ k^3 := Nat.one_le_pow _ _ (by omega)
    omega
  have h1 := Nat.le_self_pow (show 2 ≠ 0 by decide) m
  have h2 := Nat.pow_le_pow_left hn 2
  have h3 := Nat.mul_le_mul_left p h2
  have h4 := Nat.mul_le_mul_right (m^2) (Nat.one_le_pow 2 k (by omega))
  calc
    _ ≤ (849000*k^2*m^2)^3 := by
      apply Nat.pow_le_pow_left
      rw [he]
      rw [hp] at h3 ⊢
      linarith only [hn,hz,h1,h2,h3,h4]
    _ = 849000^3 * ((k^3)^2*m^6) := by ring
    _ ≤ (22000^3 * 250^2) * ((k^3)^2*m^6) := Nat.mul_le_mul_right _ (by decide)
    _ = 22000^3 * ((250*k^3)^2*m^6) := by ring
    _ ≤ 22000^3 * (m^2*m^6) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl 2))
    _ = _ := by ring


/-- A simultaneous finite budget for the main theorem, including the total
bit overhead at the scale O(m^(8/3)). The bound holds for every integer m
at or above the specified threshold. -/
theorem exists_large (m : ℕ) (hm : 250*100000^3 ≤ m) :
    ∃ n p s d t : ℕ, n+2*p=m ∧ 10000*(m+1)^64 ≤ 2^m ∧ 18 ≤ n ∧
      Moment.Budget n p s d ∧ 50 ≤ s ∧ p*s+5*s^2+8 ≤ 60*p*s ∧ t+14 ≤ p ∧
      n+2*(1+(n+2*p)+(n+2*p)^2)+p*t+8 ≤ d*t ∧
      (2*p*(n+2*p)^2 + (n^2+200*p*n^2+12*n+12*n^2) + 7)^3 ≤ 22000^3*m^8 := by
  obtain ⟨k,hk,hl,hu⟩ := cube_window m hm
  let n := m-2*(4200*k^2)
  have hc : 250*(100000*k^2) ≤ m := by
    apply le_trans _ hl
    rw [show k^3=k*k^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
  have he : n+2*(4200*k^2) = m := Nat.sub_add_cancel (by omega)
  have hn : 4000*(4200*k^2) ≤ n := by omega
  have hp : 100000^2 ≤ k^2 := Nat.pow_le_pow_left hk 2
  refine ⟨n,4200*k^2,2*k^2,36*k^4,4000*k^2, he, size_bound m (by omega),
    by omega, budget n k hk (by omega) hn, by omega, cutoff k hk, by omega, ?_, ?_⟩
  · exact amplify n k hk (he.trans_le hu)
  · exact overhead n _ m k rfl he hk hl

end GP.Nonlinear.Parameters
