/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery.BlockSensitivity
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.MaxonomialDecisionTree

@[expose] public section

/-!
# Deterministic versus bounded-error quantum query complexity

Theorem 2 of [AaronsonBenDavidKothariRaoTal2020] follows by applying the
maximum-monomial decision tree to the two quadratic bounds on degree and
block sensitivity. All three measures refer to the same total Boolean function.
-/

set_option autoImplicit false

open Qatlib.Papers.ApproxDegree20.MainResults.Definitions
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryComplexity.DegreeMethod

namespace Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery

/-- The minimum worst-case deterministic cost is bounded by exact polynomial
degree times block sensitivity, by exhibiting a tree at that budget. -/
theorem deterministic_cost_le_degree_mul_block_sensitivity {n : ℕ}
    (f : (Fin n → Bool) → Bool) : detQueryCost f ≤ exactDegree f * blockSensitivity f := by
  obtain ⟨t, ht, hdepth⟩ := exists_maxonomial_query_tree f
  have h : detQueryCost f ≤ t.MaxQueries := Nat.sInf_le ⟨t, ht, rfl⟩
  exact h.trans hdepth

/-- For every total Boolean function the optimal deterministic query count is
at most a universal constant times the fourth power of its optimal bounded-error
quantum query count. -/
theorem deterministic_cost_le_quantum_cost_fourth {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (detQueryCost f : ℝ) ≤ 16 * (6 * (3 + 2 * Real.sqrt 2)) ^ 2 *
      (quantumQueryCost f : ℝ) ^ 4 := by
  have htree : (detQueryCost f : ℝ) ≤ (exactDegree f : ℝ) * (blockSensitivity f : ℝ) := by
    exact_mod_cast deterministic_cost_le_degree_mul_block_sensitivity f
  have hblock : (blockSensitivity f : ℝ) ≤ 16 * (quantumQueryCost f : ℝ) ^ 2 := by
    exact_mod_cast block_sensitivity_le_optimal_quantum_cost_sq f
  calc
    (detQueryCost f : ℝ) ≤ _ := htree
    _ ≤ ((6 * (3 + 2 * Real.sqrt 2)) ^ 2 * (quantumQueryCost f : ℝ) ^ 2) *
        (16 * (quantumQueryCost f : ℝ) ^ 2) :=
      mul_le_mul (degree_le_optimal_quantum_cost_sq f) hblock (by positivity) (by positivity)
    _ = _ := by ring

end Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery
