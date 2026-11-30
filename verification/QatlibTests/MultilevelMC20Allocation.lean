/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MultilevelMC20.MainResults.LevelAllocation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open Qatlib.Papers.MultilevelMC20.MainResults

namespace QatlibTests.MultilevelMC20Allocation

private def σ (i : Fin 2) : ℝ := if i = 0 then 1 else 4

private def cost (_ : Fin 2) : ℝ := 1

/-- The weight of the second level is two. -/
private theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

example : levelTolerance σ cost 3 0 = 1 ∧ levelTolerance σ cost 3 1 = 2 := by
  norm_num [levelTolerance, levelWeightSum, Fin.sum_univ_two, σ, cost, sqrt_four]

example : (∑ i, cost i * (⌈σ i / levelTolerance σ cost 3 i⌉ : ℝ)) ≤ 5 := by
  have hσ (i : Fin 2) : 0 < σ i := by fin_cases i <;> norm_num [σ]
  have h := (multilevel_optimal_allocation σ cost (ε := 3) (by norm_num)
    hσ (by simp [cost])).2.2.2
  norm_num [levelWeightSum, Fin.sum_univ_two, σ, cost, sqrt_four] at h ⊢
  exact h

end QatlibTests.MultilevelMC20Allocation
