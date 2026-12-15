/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One sparse Newton linear solve

The row support, row evaluator and stored iterate determine the forward-difference matrix
in [Xue, Wu and Guo, §III.B–C](https://arxiv.org/abs/2109.08470v1).
The linear residual identity converts between the normalized solver input and the Newton
equation with the same Jacobian. The final ledger composes primitive query counts when
a solver is repeated. Circuit synthesis, approximation of derivatives, and solver accuracy
require separate analysis.
-/

@[expose] public section

namespace Qatlib.Concepts.QuantumNewton

open Matrix
open scoped BigOperators

/-- Each row evaluator depends on the coordinates named in its support table. -/
structure SparseResidual (I : Type*) (d : ℕ) where
  /-- The column queried at a row and support slot. -/
  column : I → Fin d → I
  /-- Evaluation on the retrieved coordinates. -/
  evaluate : I → (Fin d → ℝ) → ℝ

variable {I : Type*} {d : ℕ}

/-- Read a row's coordinate list and evaluate its residual. -/
def SparseResidual.residual (F : SparseResidual I d) (x : I → ℝ) (i : I) : ℝ :=
  F.evaluate i (fun r => x (F.column i r))

/-- Apply a coordinate shift to the stored iterate before taking a forward difference. -/
noncomputable def SparseResidual.forwardJacobian [DecidableEq I] (F : SparseResidual I d)
    (x : I → ℝ) (h : ℝ) : Matrix I I ℝ :=
  fun i j =>
    (F.residual (Function.update x j (x j + h)) i - F.residual x i) / h

/-- The difference is zero outside the retrieved support, even if the table repeats columns. -/
theorem SparseResidual.forward_jacobian_eq_zero [DecidableEq I] (F : SparseResidual I d)
    (x : I → ℝ) (h : ℝ) (i j : I) (hj : ∀ r, F.column i r ≠ j) :
    F.forwardJacobian x h i j = 0 := by
  have heq : (fun r => Function.update x j (x j + h) (F.column i r)) =
      (fun r => x (F.column i r)) := by
    funext r
    exact Function.update_of_ne (hj r) _ _
  simp only [SparseResidual.forwardJacobian, SparseResidual.residual, heq, sub_self, zero_div]

/-- The same retrieved coordinates suffice for both evaluations of the finite difference. -/
theorem SparseResidual.forward_jacobian_row [DecidableEq I] (F : SparseResidual I d)
    (x : I → ℝ) (h : ℝ) (i j : I) :
    F.forwardJacobian x h i j =
      (F.evaluate i (fun r => x (F.column i r) + if F.column i r = j then h else 0) -
        F.residual x i) / h := by
  have hrow : (fun r => Function.update x j (x j + h) (F.column i r)) =
      (fun r => x (F.column i r) + if F.column i r = j then h else 0) := by
    funext r
    by_cases hr : F.column i r = j
    · simp [hr]
    · simp [hr, Function.update_of_ne]
  simp only [SparseResidual.forwardJacobian, SparseResidual.residual, hrow]

/-- The Euclidean length of the finite residual vector. -/
noncomputable def residualLength [Fintype I] (b : I → ℝ) : ℝ :=
  Real.sqrt (∑ j, b j ^ 2)

/-- The load vector supplied to the normalized linear solve. -/
noncomputable def normalizedLoad [Fintype I] (b : I → ℝ) : I → ℝ :=
  fun j => b j / residualLength b

/-- A nonzero residual gives a unit load vector in the finite Euclidean norm. -/
theorem normalized_load_sum_sq [Fintype I] (b : I → ℝ) (hb : residualLength b ≠ 0) :
    (∑ j, normalizedLoad b j ^ 2) = 1 := by
  have hsq : residualLength b ^ 2 = ∑ j, b j ^ 2 := by
    exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (b j))
  simp only [normalizedLoad, div_pow, ← Finset.sum_div, ← hsq]
  exact div_self (pow_ne_zero _ hb)

/-- Scale a Jacobian by the supplied positive upper bound on its largest entry magnitude. -/
noncomputable def normalizedJacobian (J : Matrix I I ℝ) (s : ℝ) : Matrix I I ℝ :=
  s⁻¹ • J

/-- An entrywise magnitude bound transfers to the normalized matrix. -/
theorem normalized_jacobian_abs_le (J : Matrix I I ℝ) (s : ℝ) (hs : 0 < s)
    (hJ : ∀ i j, |J i j| ≤ s) (i j : I) :
    |normalizedJacobian J s i j| ≤ 1 := by
  change |s⁻¹ * J i j| ≤ 1
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs), ← div_eq_inv_mul]
  exact (div_le_one hs).mpr (hJ i j)

/-- The solver vector decodes to a Newton increment by multiplying by the load length
and dividing by the matrix scale. This identity also transports a nonzero residual. -/
theorem decoded_newton_residual [Fintype I] (J : Matrix I I ℝ) (b z : I → ℝ)
    (s : ℝ) (i : I) :
    J.mulVec (fun j => (residualLength b / s) * z j) i + b i =
      residualLength b * ((normalizedJacobian J s).mulVec z) i + b i := by
  simp only [Matrix.mulVec, dotProduct, normalizedJacobian, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [div_eq_mul_inv]
  ring

/-- A solution with the signed unit load decodes to the unscaled Newton equation. -/
theorem decoded_newton_equation [Fintype I] (J : Matrix I I ℝ) (b z : I → ℝ)
    (s : ℝ) (hb : residualLength b ≠ 0)
    (hz : (normalizedJacobian J s).mulVec z = fun i => -normalizedLoad b i) :
    J.mulVec (fun j => (residualLength b / s) * z j) = fun i => -b i := by
  funext i
  have hr := decoded_newton_residual J b z s i
  rw [hz] at hr
  have hcancel : residualLength b * -normalizedLoad b i + b i = 0 := by
    unfold normalizedLoad
    field_simp
    ring
  exact eq_neg_of_add_eq_zero_left (hr.trans hcancel)

/-- Counts of calls to the state-preparation, support and value interfaces across one solver run. -/
structure SolverQueries where
  /-- Calls to the load-state preparation. -/
  prepare : ℕ
  /-- Calls to the sparse position lookup. -/
  support : ℕ
  /-- Calls to the matrix-value lookup. -/
  value : ℕ

/-- Compose counts for memory, support and evaluator calls when each value lookup
loads and unloads a row and evaluates the function at two points. Primitive multiplicities
include the chosen implementation's uncomputation and controlled-call overheads. -/
def primitiveQueries (q : SolverQueries) (repetitions loads prepares evaluates : ℕ) :
    ℕ × ℕ × ℕ :=
  (repetitions * (q.prepare * prepares + q.value * loads),
   repetitions * (q.support + q.value * loads),
   repetitions * (q.value * evaluates))

/-- A common cap on the three solver interfaces gives separate bounds on each primitive;
the value lookup contributes the row-loading cost only to the first two ledgers. -/
theorem primitive_queries_le (q : SolverQueries) (repetitions loads prepares evaluates cap : ℕ)
    (hp : q.prepare ≤ cap) (hs : q.support ≤ cap) (hv : q.value ≤ cap) :
    let counts := primitiveQueries q repetitions loads prepares evaluates
    counts.1 ≤ repetitions * cap * (prepares + loads) ∧
      counts.2.1 ≤ repetitions * cap * (1 + loads) ∧
      counts.2.2 ≤ repetitions * cap * evaluates := by
  simp only [primitiveQueries]
  constructor
  · rw [mul_assoc, Nat.mul_add cap]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hp)
      (Nat.mul_le_mul_right _ hv))
  constructor
  · rw [mul_assoc, Nat.mul_add cap, Nat.mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hs (Nat.mul_le_mul_right _ hv))
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv)

/-- Add the time for repeated solver invocations and for the final memory update. Times for
the three solver interfaces already include their primitive lookups and arithmetic. -/
def stepQueryTime (q : SolverQueries)
    (repetitions prepTime supportTime valueTime internalTime updateTime : ℕ) : ℕ :=
  repetitions *
    (q.prepare * prepTime + q.support * supportTime + q.value * valueTime + internalTime) +
      updateTime

/-- Interface-count caps and independently budgeted solver work bound the time of one step.
Callers can use either a plain or a variable-time solver count bound with this ledger. -/
theorem step_query_time_le (q : SolverQueries)
    (repetitions prepTime supportTime valueTime internalTime updateTime cap : ℕ)
    (hp : q.prepare ≤ cap) (hs : q.support ≤ cap) (hv : q.value ≤ cap) :
    stepQueryTime q repetitions prepTime supportTime valueTime internalTime updateTime ≤
      repetitions * (cap * (prepTime + supportTime + valueTime) + internalTime) + updateTime := by
  unfold stepQueryTime
  rw [Nat.mul_add cap, Nat.mul_add cap]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ hs))
    (Nat.mul_le_mul_right _ hv)) internalTime

end Qatlib.Concepts.QuantumNewton
