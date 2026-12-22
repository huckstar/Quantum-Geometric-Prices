import Std

/-! Integer certificate for Appendix I.1 of the IQP manuscript.
Values in this file are exact integers. No floating point or native decision
procedure is used. This verifies the finite calculation, not its analytic
relationship to a Gaussian integral. -/
namespace GP.Grid
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
def scale : Nat := 10^25

/-- Endpoint is given in thousandths. Pair the term of even index j with
the next term. u / v represents scale times (x/1000)^(p+1+2j)/(2^j j!).
Keep the positive and negative sums separate to avoid truncated subtraction. -/
def terms (x p : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Int
| 0, _, _, _, a, b => Int.ofNat a - Int.ofNat b
| k+1,j,u,v,a,b =>
  terms x p k (j+2) (u*x^4) (v*4000000000000*(j+1)*(j+2))
    (a+u/(v*(p+1+2*j))) (b+u*x^2/(v*2000000*(j+1)*(p+3+2*j)))

def endpoint (x p : Nat) : Int :=
  terms x p 90 0 (x^(p+1)*scale) (1000^(p+1)) 0 0

def targetBand (a b : Nat) := 2 * (endpoint b 2 - endpoint a 2)
def target := targetBand 440 1271 + targetBand 1559 2240 +
              targetBand 2508 3189 + targetBand 3476 4252

def F (x : Int) : Int :=
  let v := endpoint (min x.natAbs 9000) 0
  if x < 0 then -v else v

def shiftedBand (t a b : Int) :=
  F (2*(b-t)) - F (2*(a-t)) + F (2*(b+t)) - F (2*(a+t))

def shifted (i : Nat) : Int :=
  let t := Int.ofNat (10*i)
  shiftedBand t 440 1271 + shiftedBand t 1559 2240 +
  shiftedBand t 2508 3189 + shiftedBand t 3476 4252

def gridTest (i : Nat) := decide (shifted i * 100000 < 179192 * (scale : Int))

theorem target_lower : 182487 * (scale : Int) < target * 100000 := by decide +kernel

def fact : Nat → Nat
| 0 => 1
| k+1 => (k+1) * fact k

theorem remainder_arithmetic : scale * 9^363 < 2^180 * fact 180 := by decide +kernel
theorem tail_arithmetic : (27 : Nat)^40 * 9 > 10^57 := by decide +kernel

def block (n : Nat) := (List.range 7).all fun j => gridTest (7 * n + j)

/-- Each proof below checks seven shifts, using kernel reduction.
The block size bounds the cost of each independent reduction. -/
private theorem checked_0 : block 0 = true := by decide +kernel
private theorem checked_1 : block 1 = true := by decide +kernel
private theorem checked_2 : block 2 = true := by decide +kernel
private theorem checked_3 : block 3 = true := by decide +kernel
private theorem checked_4 : block 4 = true := by decide +kernel
private theorem checked_5 : block 5 = true := by decide +kernel
private theorem checked_6 : block 6 = true := by decide +kernel
private theorem checked_7 : block 7 = true := by decide +kernel
private theorem checked_8 : block 8 = true := by decide +kernel
private theorem checked_9 : block 9 = true := by decide +kernel
private theorem checked_10 : block 10 = true := by decide +kernel
private theorem checked_11 : block 11 = true := by decide +kernel
private theorem checked_12 : block 12 = true := by decide +kernel
private theorem checked_13 : block 13 = true := by decide +kernel
private theorem checked_14 : block 14 = true := by decide +kernel
private theorem checked_15 : block 15 = true := by decide +kernel
private theorem checked_16 : block 16 = true := by decide +kernel
private theorem checked_17 : block 17 = true := by decide +kernel
private theorem checked_18 : block 18 = true := by decide +kernel
private theorem checked_19 : block 19 = true := by decide +kernel
private theorem checked_20 : block 20 = true := by decide +kernel
private theorem checked_21 : block 21 = true := by decide +kernel
private theorem checked_22 : block 22 = true := by decide +kernel
private theorem checked_23 : block 23 = true := by decide +kernel
private theorem checked_24 : block 24 = true := by decide +kernel
private theorem checked_25 : block 25 = true := by decide +kernel
private theorem checked_26 : block 26 = true := by decide +kernel
private theorem checked_27 : block 27 = true := by decide +kernel
private theorem checked_28 : block 28 = true := by decide +kernel
private theorem checked_29 : block 29 = true := by decide +kernel
private theorem checked_30 : block 30 = true := by decide +kernel
private theorem checked_31 : block 31 = true := by decide +kernel
private theorem checked_32 : block 32 = true := by decide +kernel
private theorem checked_33 : block 33 = true := by decide +kernel
private theorem checked_34 : block 34 = true := by decide +kernel
private theorem checked_35 : block 35 = true := by decide +kernel
private theorem checked_36 : block 36 = true := by decide +kernel
private theorem checked_37 : block 37 = true := by decide +kernel
private theorem checked_38 : block 38 = true := by decide +kernel
private theorem checked_39 : block 39 = true := by decide +kernel
private theorem checked_40 : block 40 = true := by decide +kernel
private theorem checked_41 : block 41 = true := by decide +kernel
private theorem checked_42 : block 42 = true := by decide +kernel
private theorem checked_43 : block 43 = true := by decide +kernel
private theorem checked_44 : block 44 = true := by decide +kernel
private theorem checked_45 : block 45 = true := by decide +kernel
private theorem checked_46 : block 46 = true := by decide +kernel
private theorem checked_47 : block 47 = true := by decide +kernel
private theorem checked_48 : block 48 = true := by decide +kernel
private theorem checked_49 : block 49 = true := by decide +kernel
private theorem checked_50 : block 50 = true := by decide +kernel
private theorem checked_51 : block 51 = true := by decide +kernel
private theorem checked_52 : block 52 = true := by decide +kernel
private theorem checked_53 : block 53 = true := by decide +kernel
private theorem checked_54 : block 54 = true := by decide +kernel
private theorem checked_55 : block 55 = true := by decide +kernel
private theorem checked_56 : block 56 = true := by decide +kernel
private theorem checked_57 : block 57 = true := by decide +kernel
private theorem checked_58 : block 58 = true := by decide +kernel
private theorem checked_59 : block 59 = true := by decide +kernel
private theorem checked_60 : block 60 = true := by decide +kernel
private theorem all_blocks : ∀ i < 61, block i = true := by
  intro i hi
  by_cases h0 : i = 0
  · subst i; exact checked_0
  by_cases h1 : i = 1
  · subst i; exact checked_1
  by_cases h2 : i = 2
  · subst i; exact checked_2
  by_cases h3 : i = 3
  · subst i; exact checked_3
  by_cases h4 : i = 4
  · subst i; exact checked_4
  by_cases h5 : i = 5
  · subst i; exact checked_5
  by_cases h6 : i = 6
  · subst i; exact checked_6
  by_cases h7 : i = 7
  · subst i; exact checked_7
  by_cases h8 : i = 8
  · subst i; exact checked_8
  by_cases h9 : i = 9
  · subst i; exact checked_9
  by_cases h10 : i = 10
  · subst i; exact checked_10
  by_cases h11 : i = 11
  · subst i; exact checked_11
  by_cases h12 : i = 12
  · subst i; exact checked_12
  by_cases h13 : i = 13
  · subst i; exact checked_13
  by_cases h14 : i = 14
  · subst i; exact checked_14
  by_cases h15 : i = 15
  · subst i; exact checked_15
  by_cases h16 : i = 16
  · subst i; exact checked_16
  by_cases h17 : i = 17
  · subst i; exact checked_17
  by_cases h18 : i = 18
  · subst i; exact checked_18
  by_cases h19 : i = 19
  · subst i; exact checked_19
  by_cases h20 : i = 20
  · subst i; exact checked_20
  by_cases h21 : i = 21
  · subst i; exact checked_21
  by_cases h22 : i = 22
  · subst i; exact checked_22
  by_cases h23 : i = 23
  · subst i; exact checked_23
  by_cases h24 : i = 24
  · subst i; exact checked_24
  by_cases h25 : i = 25
  · subst i; exact checked_25
  by_cases h26 : i = 26
  · subst i; exact checked_26
  by_cases h27 : i = 27
  · subst i; exact checked_27
  by_cases h28 : i = 28
  · subst i; exact checked_28
  by_cases h29 : i = 29
  · subst i; exact checked_29
  by_cases h30 : i = 30
  · subst i; exact checked_30
  by_cases h31 : i = 31
  · subst i; exact checked_31
  by_cases h32 : i = 32
  · subst i; exact checked_32
  by_cases h33 : i = 33
  · subst i; exact checked_33
  by_cases h34 : i = 34
  · subst i; exact checked_34
  by_cases h35 : i = 35
  · subst i; exact checked_35
  by_cases h36 : i = 36
  · subst i; exact checked_36
  by_cases h37 : i = 37
  · subst i; exact checked_37
  by_cases h38 : i = 38
  · subst i; exact checked_38
  by_cases h39 : i = 39
  · subst i; exact checked_39
  by_cases h40 : i = 40
  · subst i; exact checked_40
  by_cases h41 : i = 41
  · subst i; exact checked_41
  by_cases h42 : i = 42
  · subst i; exact checked_42
  by_cases h43 : i = 43
  · subst i; exact checked_43
  by_cases h44 : i = 44
  · subst i; exact checked_44
  by_cases h45 : i = 45
  · subst i; exact checked_45
  by_cases h46 : i = 46
  · subst i; exact checked_46
  by_cases h47 : i = 47
  · subst i; exact checked_47
  by_cases h48 : i = 48
  · subst i; exact checked_48
  by_cases h49 : i = 49
  · subst i; exact checked_49
  by_cases h50 : i = 50
  · subst i; exact checked_50
  by_cases h51 : i = 51
  · subst i; exact checked_51
  by_cases h52 : i = 52
  · subst i; exact checked_52
  by_cases h53 : i = 53
  · subst i; exact checked_53
  by_cases h54 : i = 54
  · subst i; exact checked_54
  by_cases h55 : i = 55
  · subst i; exact checked_55
  by_cases h56 : i = 56
  · subst i; exact checked_56
  by_cases h57 : i = 57
  · subst i; exact checked_57
  by_cases h58 : i = 58
  · subst i; exact checked_58
  by_cases h59 : i = 59
  · subst i; exact checked_59
  by_cases h60 : i = 60
  · subst i; exact checked_60
  omega

/-- Every one of the 427 shifted masses passes the upper test. -/
theorem all_grid_points (i : Nat) (hi : i ≤ 426) :
    shifted i * 100000 < 179192 * (scale : Int) := by
  have h := List.all_eq_true.mp (all_blocks (i / 7) (by omega)) (i % 7)
    (List.mem_range.mpr (by omega))
  change gridTest (7 * (i / 7) + i % 7) = true at h
  rw [show 7 * (i / 7) + i % 7 = i by omega] at h
  exact of_decide_eq_true h
end GP.Grid
