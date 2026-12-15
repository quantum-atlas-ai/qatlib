/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Discrete.Graphs.PlanarOutput.PlanarAccess
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Output-sensitive combine-and-conquer accounting

[FukuzawaEtAl2025QuantumCombine], Theorems 2 and 7. The proof treats
per-block quantum search or bridge costs as inputs and checks the scaling
calculation for reporting the discovered points.
-/

@[expose] public section

namespace Qatlib.Papers.QCombine25.BlockCosts

open scoped BigOperators

/-- The square-root block work when the number of blocks is the output size. -/
noncomputable def blockWork (input output : ℝ) : ℝ :=
  output * Real.sqrt (input / output)

/-- The block work equals the square-root input-output product. -/
theorem block_work_eq {input output : ℝ} (positive : 0 < output) :
    blockWork input output = Real.sqrt (input * output) := by
  have nonzero := ne_of_gt positive
  calc
    blockWork input output = Real.sqrt (output ^ 2) * Real.sqrt (input / output) := by
      rw [blockWork, Real.sqrt_sq positive.le]
    _ = Real.sqrt (output ^ 2 * (input / output)) := by rw [Real.sqrt_mul (sq_nonneg output)]
    _ = Real.sqrt (input * output) := by
      congr 1
      field_simp [nonzero]

/-- Writing every distinct output is linear in the output count and is
dominated by the square-root profile when the output fits in the input. -/
theorem output_le_block_work {input output : ℝ} (positive : 0 < output)
    (fits : output ≤ input) : output ≤ blockWork input output := by
  rw [block_work_eq positive]
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right fits positive.le

/-- The local hull walks cost at most one output-sensitive block work
unit when the sum of local outputs is at most the global output. -/
theorem local_output_work_le {B : Type} [Fintype B] (localOutput : B → ℝ)
    {input output : ℝ} (fits : (∑ b, localOutput b) ≤ output) :
    (∑ b, localOutput b * Real.sqrt (input / output)) ≤ blockWork input output := by
  rw [blockWork, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right fits (Real.sqrt_nonneg _)

/-- Exact accounting of query calls, non-query work and emitted records.
The per-record unit models classical output operations. -/
structure Work where
  queries : Nat
  nonQuerySteps : Nat
  emitted : Nat

/-- Total charged operations, including the explicit output. -/
def Work.time (work : Work) : Nat :=
  work.queries + work.nonQuerySteps + work.emitted

end Qatlib.Papers.QCombine25.BlockCosts
