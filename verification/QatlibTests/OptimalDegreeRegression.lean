/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery.AttainedCost

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.QueryComplexity.DegreeMethod (exactDegree)
open Qatlib.Papers.ApproxDegree20.MainResults.Definitions
open Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery (feasibleQueryCounts)
open Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery

example (f : (Fin 0 → Bool) → Bool) : exactDegree f = 0 := exact_degree_empty_input f

example (f : (Fin 3 → Bool) → Bool) : 3 ∈ feasibleQueryCounts f :=
  full_reader_cost_feasible (0 : Fin 3) f

example {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (exactDegree f : ℝ) ≤ (6 * (3 + 2 * Real.sqrt 2)) ^ 2 * (quantumQueryCost f : ℝ) ^ 2 :=
  degree_le_optimal_quantum_cost_sq f
