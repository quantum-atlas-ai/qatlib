/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Resource ledger for a linear one-sparse Hamiltonian

This concrete run of [Wiebe et al.](https://arxiv.org/abs/1011.3489v2),
Eqs. (14), (48)–(52), and (65), uses
eight qubits, `H(t) = t Z₀`, a constant envelope `3/2` and precision `1/4`.
The six-colour word includes identity factors. The arithmetic witness concerns the
same word throughout, with separate bit budgets for times and matrix entries.
-/

@[expose] public section

namespace Qatlib.Papers.QDynamics10.MainResults

/-- A ceiling binary logarithm is certified by adjacent powers of two. -/
def InBitBudget (bits : ℕ) (value : ℚ) : Prop :=
  (2 : ℚ) ^ (bits - 1) < value ∧ value ≤ (2 : ℚ) ^ bits

/-- Eq. (49), specialised to Suzuki order one and envelope integral three halves. -/
def linearSegmentationConstant : ℕ := Nat.sqrt ((24 * 3 / 2) ^ 3 * 4)

/-- The number of segments including the truncated final segment. -/
def linearSegments : ℕ := 1 + linearSegmentationConstant

/-- Eq. (14) uses the derivative bound one and the distinct time/value error budgets. -/
theorem linear_schedule_bit_budgets :
    InBitBudget 7 ((32 : ℚ) / (1 / 4)) ∧
      InBitBudget 6 ((8 : ℚ) ^ 2) ∧ 2 * 7 + 6 = (20 : ℕ) := by
  norm_num [InBitBudget]

/-- Eq. (65) counts bit queries for all factors, including the padded identities. -/
theorem linear_schedule_query_budget :
    linearSegments = 433 ∧ linearSegments * 12 = 5196 ∧ linearSegments * 2 = 866 ∧
      linearSegments * 12 * (4 * 8 * (1 + 2)) = 498816 ∧
      linearSegments * 12 * (3 * 20) = 311760 ∧
      linearSegments * 12 * (4 * 8 * (1 + 2) + 3 * 20) = 810576 ∧
      (2 * linearSegmentationConstant + 1) * 12 *
        (4 * 8 * (1 + 2) + 3 * 20) = 1619280 ∧
      2 * (linearSegments * 12) = 10392 ∧ 4 * linearSegments = 1732 := by
  decide +kernel

/-- The reciprocal cube of the native step width in Eqs. (51)–(52). -/
def stepReciprocalCube : ℕ := linearSegmentationConstant ^ 2 * linearSegments

/-- The native step width requires 433 segments and truncation of the last segment. -/
theorem native_step_cube :
    stepReciprocalCube = 80808192 ∧ 432 ^ 3 < stepReciprocalCube ∧
      stepReciprocalCube < 433 ^ 3 := by
  decide +kernel

/-- Round an untruncated midpoint to the nearest seven-bit mesh index, breaking ties down. -/
def regularMidpointIndex (p : ℕ) : ℕ :=
  [64, 32, 16, 8, 4, 2, 1].foldl (fun q b =>
    if stepReciprocalCube * (2 * (q + b) - 1) ^ 3 < ((2 * p + 1) * 128) ^ 3
    then q + b else q) 0

/-- The final midpoint saturates the mesh and the word's rounded phase has the stated coefficient. -/
theorem linear_schedule_rounded_phase :
    stepReciprocalCube * 125 ^ 3 < (432 * 128) ^ 3 ∧
    ((List.range 432).map regularMidpointIndex).sum = 27626 ∧
    ((27626 : ℚ) - 432 * 127) / 128 = -(13619 : ℚ) / 64 := by
  refine ⟨by decide +kernel, by decide +kernel, by norm_num⟩

/-- The unrounded midpoint word has action one half, including the truncated segment. -/
theorem linear_schedule_unrounded_phase (s : ℚ) :
    432 ^ 2 / 2 * s ^ 2 + (1 / 2 + 216 * s) * (1 - 432 * s) = 1 / 2 := by
  ring

/-- The exact coefficient of the rounded phase yields the seven-bit time error bound
for every step width between the two reciprocal integer brackets. -/
theorem linear_schedule_time_error (s : ℝ) (h₁ : 1 / 433 ≤ s) (h₂ : s ≤ 1 / 432) :
    |127 / 128 - (13619 / 64) * s - 1 / 2| ≤ 1 / 128 := by
  rw [abs_le]
  constructor <;> linarith

/-- The jump example's trimmed intervals and retained phase use the same exact arithmetic. -/
theorem piecewise_schedule_retained_phase :
    let δ : ℚ := 1 / 512
    let left := 1 / 2 - δ
    let right := 1 / 2 + δ
    let last := 1 - δ
    1 - ((left - δ) + (last - right)) = 1 / 128 ∧
      (left ^ 2 - δ ^ 2) / 2 + (last ^ 2 - right ^ 2) / 2 + last - right = 127 / 128 ∧
      (2 : ℚ) * (1 / 128) < (1 / 4) / 6 := by
  norm_num

/-- The two retained segments of the jump example use 477 steps each and a 22-bit value register. -/
theorem piecewise_schedule_query_budget :
    InBitBudget 8 ((64 : ℚ) / (1 / 4)) ∧ 2 * 8 + 6 = (22 : ℕ) ∧
      (476 : ℚ) < 24 * 2 * (1 / 2 - 2 * (1 / 512)) * (5 / 3) * 12 ∧
      (24 * 2 * (1 / 2 - 2 * (1 / 512)) * (5 / 3) * 12 : ℚ) ≤ 477 ∧
      2 * 477 * 12 = (11448 : ℕ) ∧
      11448 * (4 * 8 * (1 + 2) + 3 * 22) = (1854576 : ℕ) := by
  norm_num [InBitBudget]

end Qatlib.Papers.QDynamics10.MainResults
