/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Walks.WalkWitness.Certificates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Crop replacement costs and divide-and-conquer time

[JefferyPass2024MultiWalk], Theorems 4.1 and 4.13. Squared norms of
orthogonal child blocks are summed with the two reciprocal replacement
scales. The numeric proof assumes the supplied child witness components;
it does not construct the glued working bases.
-/

@[expose] public section

namespace Qatlib.Papers.MultiWalk24.Replacement

open scoped BigOperators

/-- Squared norm of one replacement block with a prescribed scale. -/
noncomputable def scaledBlockNormSq {I : Type} [Fintype I]
    (scale parent : ℝ) (child : I → ℝ) : ℝ :=
  ∑ i, (Real.sqrt scale * parent * child i) ^ 2

/-- With orthogonal coordinates, squaring the positive or negative
replacement scale multiplies the child's squared norm by that scale. -/
theorem scaled_block_norm_sq {I : Type} [Fintype I] {scale : ℝ} (nonnegative : 0 ≤ scale)
    (parent : ℝ) (child : I → ℝ) :
    scaledBlockNormSq scale parent child = scale * parent ^ 2 * (∑ i, child i ^ 2) := by
  rw [scaledBlockNormSq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_pow, Real.sq_sqrt nonnegative]

/-- The cropped witness costs after switch replacement. The first
expression is the positive cost, and the second is the negative cost. -/
theorem switch_replacement_costs {E : Type} [Fintype E]
    {Child : E → Type} [∀ e, Fintype (Child e)]
    (scale parentPositive parentNegative : E → ℝ)
    (childPositive childNegative : ∀ e, Child e → ℝ)
    (positive : ∀ e, 0 < scale e) :
    (∑ e, scaledBlockNormSq (scale e / 2) (parentPositive e) (childPositive e)) =
        (∑ e, (scale e / 2) * parentPositive e ^ 2 * (∑ i, childPositive e i ^ 2)) ∧
    (∑ e, scaledBlockNormSq (2 / scale e) (parentNegative e) (childNegative e)) =
        (∑ e, (2 / scale e) * parentNegative e ^ 2 * (∑ i, childNegative e i ^ 2)) := by
  constructor
  · exact Finset.sum_congr rfl fun e _ =>
      scaled_block_norm_sq (div_nonneg (positive e).le (by positivity)) _ _
  · exact Finset.sum_congr rfl fun e _ =>
      scaled_block_norm_sq (div_nonneg (by positivity) (positive e).le) _ _

/-- Theorem 4.13 time ledger indexed by recursion depth. -/
noncomputable def timeBound (branching : Nat) (auxiliary : Nat → ℝ) : Nat → ℝ
  | 0 => 2 * auxiliary 0
  | depth + 1 =>
      Real.sqrt (branching * timeBound branching auxiliary depth ^ 2 +
        4 * auxiliary (depth + 1) ^ 2)

/-- The quadratic recurrence admits the paper's additive upper estimate. -/
theorem quadratic_step_le (branching : Nat) {recursive auxiliary : ℝ}
    (recursiveNonnegative : 0 ≤ recursive) (auxiliaryNonnegative : 0 ≤ auxiliary) :
    Real.sqrt (branching * recursive ^ 2 + 4 * auxiliary ^ 2) ≤
      Real.sqrt branching * recursive + 2 * auxiliary := by
  have recNonnegative : 0 ≤ Real.sqrt branching * recursive :=
    mul_nonneg (Real.sqrt_nonneg _) recursiveNonnegative
  apply (Real.sqrt_le_left (by linarith : 0 ≤ Real.sqrt branching * recursive + 2 * auxiliary)).mpr
  have recSquare : (Real.sqrt branching * recursive) ^ 2 = branching * recursive ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg branching)]
  nlinarith [mul_nonneg recNonnegative auxiliaryNonnegative]

end Qatlib.Papers.MultiWalk24.Replacement
