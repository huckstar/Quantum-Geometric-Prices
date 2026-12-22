import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear sketches of fixed-wiring Boolean samplers

The input is a vector over the binary field. Each fresh wire can be
an arbitrary affine form or a binary function of two affine forms.
The latter includes AND. The final m outputs are affine forms.
All inputs and earlier wires remain available at each step, so the
model allows unrestricted fan-out. Arbitrary seed-only constants are
allowed, which includes affine functions of independent random bits.
The coefficient rows, wiring, and binary operations are fixed.

The sketch below is constructed from the syntax. It records two linear
forms per binary operation and one per output. Free affine operations
add no rows. Even on a fixed tape the entire final word is invariant
under every shift in the kernel of this one sketch.
-/

noncomputable section

namespace GP.Gates

open Module

abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit

variable {E Ω : Type*} [AddCommGroup E] [Module Bit E] {m n : ℕ}

/-- Every affine combination of the input, previous wires and seed bits
has this form. The seed contributes only an input-independent offset. -/
structure Form (E Ω : Type*) [AddCommGroup E] [Module Bit E] (n : ℕ) where
  row : E →ₗ[Bit] Bit
  earlier : Word n →ₗ[Bit] Bit
  offset : Ω → Bit

namespace Form

def eval (a : Form E Ω n) (r : Ω) (x : E) (w : Word n) : Bit :=
  a.row x + a.earlier w + a.offset r

/-- The change in an operand when the existing wires change by Δ b. -/
def change (a : Form E Ω n) (Δ : E →ₗ[Bit] Word n) : E →ₗ[Bit] Bit :=
  a.row + a.earlier.comp Δ

theorem eval_add (a : Form E Ω n) (r : Ω) (x b : E) (w : Word n)
    (Δ : E →ₗ[Bit] Word n) :
    a.eval r (x+b) (w + Δ b) = a.eval r x w + a.change Δ b := by
  simp only [eval, change, map_add, LinearMap.add_apply, LinearMap.comp_apply]
  ac_rfl

end Form

/-- Prepend one wire. -/
def push (z : Bit) (w : Word n) : Word (n+1) := Fin.cons z w

/-- Prepend one coefficient row to a sketch or a wire displacement. -/
def prepend (u : E →ₗ[Bit] Bit) (v : E →ₗ[Bit] Word n) :
    E →ₗ[Bit] Word (n+1) where
  toFun x := push (u x) (v x)
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp [push]
  map_smul' a x := by
    funext i
    cases i using Fin.cases <;> simp [push]

theorem push_add (z : Bit) (w : Word n) (u : E →ₗ[Bit] Bit)
    (v : E →ₗ[Bit] Word n) (b : E) :
    push (z + u b) (w + v b) = push z w + prepend u v b := by
  funext i
  cases i using Fin.cases <;> simp [push, prepend]

theorem prepend_zero (u : E →ₗ[Bit] Bit) (v : E →ₗ[Bit] Word n) (b : E) :
    prepend u v b = 0 ↔ u b = 0 ∧ v b = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [prepend, push] using congrFun h 0,
      funext fun i => by simpa [prepend, push] using congrFun h i.succ⟩
  · rintro ⟨h₁,h₂⟩
    funext i
    cases i using Fin.cases <;> simp [prepend, push, h₁, h₂]

/-- A program suffix with n wires already computed. Each new wire is
available to every following instruction. A complete circuit has n = 0. -/
inductive Circuit (E Ω : Type*) [AddCommGroup E] [Module Bit E] (m : ℕ) : ℕ → Type _
  | out {n : ℕ} (rows : Fin m → Form E Ω n) : Circuit E Ω m n
  | affine {n : ℕ} (a : Form E Ω n) (rest : Circuit E Ω m (n+1)) : Circuit E Ω m n
  | binary {n : ℕ} (op : Bit → Bit → Bit) (a b : Form E Ω n)
      (rest : Circuit E Ω m (n+1)) : Circuit E Ω m n

namespace Circuit

/-- AND is multiplication over the binary field. -/
def andGate (a b : Form E Ω n) (rest : Circuit E Ω m (n+1)) : Circuit E Ω m n :=
  .binary (· * ·) a b rest

def eval : {n : ℕ} → Circuit E Ω m n → Ω → E → Word n → Word m
  | _, .out rows, r, x, w => fun i => (rows i).eval r x w
  | _, .affine a rest, r, x, w => rest.eval r x (push (a.eval r x w) w)
  | _, .binary op a b rest, r, x, w =>
    rest.eval r x (push (op (a.eval r x w) (b.eval r x w)) w)

def cost : {n : ℕ} → Circuit E Ω m n → ℕ
  | _, .out _ => 0
  | _, .affine _ rest => rest.cost
  | _, .binary _ _ _ rest => rest.cost + 1

def rowCount : {n : ℕ} → Circuit E Ω m n → ℕ
  | _, .out _ => m
  | _, .affine _ rest => rest.rowCount
  | _, .binary _ _ _ rest => rest.rowCount + 2

theorem row_count (C : Circuit E Ω m n) : C.rowCount = 2 * C.cost + m := by
  induction C with
  | out rows => simp [rowCount, cost]
  | affine a rest ih => exact ih
  | binary op a b rest ih =>
    simp only [rowCount, cost]
    omega

/-- A free gate propagates its linear change. For a binary gate both
operand changes are recorded in the sketch, so on the kernel the new
wire changes by zero. Record the m output changes at the end. -/
def sketch : {n : ℕ} → (C : Circuit E Ω m n) → (E →ₗ[Bit] Word n) →
    (E →ₗ[Bit] Word C.rowCount)
  | _, .out rows, Δ => LinearMap.pi fun i => (rows i).change Δ
  | _, .affine a rest, Δ => rest.sketch (prepend (a.change Δ) Δ)
  | _, .binary _ a b rest, Δ =>
    prepend (a.change Δ) (prepend (b.change Δ) (rest.sketch (prepend 0 Δ)))

/-- Induction invariant for arbitrary intermediate wire values. -/
theorem eval_shift (C : Circuit E Ω m n) (Δ : E →ₗ[Bit] Word n) (b : E)
    (h : C.sketch Δ b = 0) (r : Ω) (x : E) (w : Word n) :
    C.eval r (x+b) (w + Δ b) = C.eval r x w := by
  induction C with
  | out rows =>
    funext i
    have hi : (rows i).change Δ b = 0 := congrFun h i
    simp only [eval, Form.eval_add, hi, add_zero]
  | affine a rest ih =>
    rw [eval, eval, Form.eval_add, push_add]
    exact ih _ h _
  | binary op a a' rest ih =>
    change prepend (a.change Δ)
      (prepend (a'.change Δ) (rest.sketch (prepend 0 Δ))) b = 0 at h
    rw [prepend_zero, prepend_zero] at h
    obtain ⟨ha, ha', hrest⟩ := h
    rw [eval, eval, Form.eval_add, Form.eval_add, ha, ha', add_zero, add_zero]
    have hw (z : Bit) : push z (w + Δ b) = push z w + prepend 0 Δ b := by
      simpa using push_add z w (0 : E →ₗ[Bit] Bit) Δ b
    rw [hw]
    exact ih _ hrest _

/-- A complete sampler starts without previously computed wires. -/
def run (C : Circuit E Ω m 0) (r : Ω) (x : E) : Word m :=
  C.eval r x 0

/-- The same linear map is used for every random tape. -/
def readout (C : Circuit E Ω m 0) : E →ₗ[Bit] Word C.rowCount :=
  C.sketch 0

def kernel (C : Circuit E Ω m 0) : Submodule Bit E :=
  LinearMap.ker C.readout

theorem run_shift (C : Circuit E Ω m 0) (r : Ω) (x b : E) (hb : b ∈ C.kernel) :
    C.run r (x+b) = C.run r x := by
  have h : C.sketch 0 b = 0 := LinearMap.mem_ker.mp hb
  simpa [run] using C.eval_shift 0 b h r x 0

theorem same_readout (C : Circuit E Ω m 0) (r : Ω) {x y : E}
    (h : C.readout x = C.readout y) : C.run r x = C.run r y := by
  have hb : x - y ∈ C.kernel := LinearMap.mem_ker.mpr (by rw [map_sub, h, sub_self])
  simpa [add_comm] using C.run_shift r y (x-y) hb

/-- The finite sum permits an arbitrary input-independent distribution
on tapes. A product of fair random bits is one special case. -/
def law [Fintype Ω] (C : Circuit E Ω m 0) (μ : Ω → ℝ) (x : E) (y : Word m) : ℝ :=
  ∑ r, if C.run r x = y then μ r else 0

theorem law_nonneg [Fintype Ω] (C : Circuit E Ω m 0) (μ : Ω → ℝ)
    (hμ : ∀ r, 0 ≤ μ r) (x : E) (y : Word m) : 0 ≤ C.law μ x y := by
  refine Finset.sum_nonneg ?_
  intro r _
  split
  · exact hμ r
  · exact le_rfl

theorem law_sum [Fintype Ω] (C : Circuit E Ω m 0) (μ : Ω → ℝ)
    (hμ : ∑ r, μ r = 1) (x : E) : ∑ y, C.law μ x y = 1 := by
  unfold law
  rw [Finset.sum_comm]
  simp [hμ]

theorem law_shift [Fintype Ω] (C : Circuit E Ω m 0) (μ : Ω → ℝ)
    (x b : E) (hb : b ∈ C.kernel) :
    C.law μ (x+b) = C.law μ x := by
  funext y
  simp only [law, run_shift C _ x b hb]


theorem readout_rank (C : Circuit E Ω m 0) :
    finrank Bit (LinearMap.range C.readout) ≤ 2 * C.cost + m := by
  have h := (LinearMap.range C.readout).finrank_le
  change _ ≤ finrank Bit (Fin C.rowCount → Bit) at h
  rw [finrank_pi, Fintype.card_fin] at h
  exact h.trans_eq C.row_count

variable [FiniteDimensional Bit E]

/-- If A is the number of binary gates, the common kernel has
codimension at most 2A+m. No seed-dependent row is counted. -/
theorem kernel_dimension (C : Circuit E Ω m 0) :
    finrank Bit E ≤ 2 * C.cost + m + finrank Bit C.kernel := by
  rw [← C.readout.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_right C.readout_rank _

theorem common_kernel [Fintype Ω] (C : Circuit E Ω m 0) (μ : Ω → ℝ) :
    ∃ U : Submodule Bit E, (∀ x b, b ∈ U → C.law μ (x+b) = C.law μ x) ∧
      finrank Bit E ≤ 2 * C.cost + m + finrank Bit U :=
  ⟨C.kernel, C.law_shift μ, C.kernel_dimension⟩

/-- Transfer any upper bound on invariant dimension to a binary gate
lower bound. The term m accounts for the output forms. -/
theorem cost_of_kernel_bound [Fintype Ω] (C : Circuit E Ω m 0) (μ : Ω → ℝ)
    {D : ℝ} (h : ∀ U : Submodule Bit E, (∀ x b, b ∈ U → C.law μ (x+b) = C.law μ x) →
      (finrank Bit U : ℝ) ≤ D) :
    (finrank Bit E : ℝ) / 2 - (D + m) / 2 ≤ C.cost := by
  have hdim : (finrank Bit E : ℝ) ≤ 2 * (C.cost : ℝ) + m + finrank Bit C.kernel :=
    by exact_mod_cast C.kernel_dimension
  linarith only [hdim, h C.kernel (C.law_shift μ)]

end Circuit

end GP.Gates
