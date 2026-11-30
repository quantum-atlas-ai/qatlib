/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ApproxDegree20.MainResults.HammingWeightTail

/-! Strict consumer for a weight-changing permutation on two levels. -/

set_option warningAsError true
open scoped BigOperators Matrix
open Qatlib.Papers.ApproxDegree20.MainResults

namespace QatlibTests.Papers.ApproxDegree20.HammingWeightTail

private def swapLevels : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if j = i.rev then 1 else 0

/-- The two-level swap exactly preserves squared mass. -/
private theorem swap_is_contraction (v : Fin 2 → ℝ) :
    (∑ i, (swapLevels *ᵥ v) i ^ 2) ≤ ∑ i, v i ^ 2 := by
  have h (i : Fin 2) : (swapLevels *ᵥ v) i = v i.rev := by
    simp [swapLevels, Matrix.mulVec, dotProduct]
  simp only [h, Fin.sum_univ_two]
  change v 1 ^ 2 + v 0 ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2
  rw [add_comm]

example (v : Fin 2 → ℝ) :
    (∑ i, (i.val : ℝ) * (swapLevels *ᵥ v) i ^ 2) ≤
      ∑ i, ((i.val + 1 : ℕ) : ℝ) * v i ^ 2 := by
  apply weighted_mass_mulVec_le Fin.val 1 1 (fun i => Nat.le_of_lt_succ i.isLt)
    swapLevels swap_is_contraction _ v
  intro i j h
  have hi := i.isLt
  omega

end QatlibTests.Papers.ApproxDegree20.HammingWeightTail
