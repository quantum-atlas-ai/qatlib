/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FastMixing26.MainResults.ClusterTreeWeights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Strict consumer for weighted cluster trees

The two labels have different weights and different sets of valid children.
The exact weighted mass of a chain of length two is checked, as is the bound
obtained from the maximum outgoing mass.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QatlibTests.ClusterTreeRegression

open Qatlib.Papers.FastMixing26

/-- Label zero allows both children, and label one allows only itself. -/
private def adjacent (x : Fin 2) : Finset (Fin 2) := if x = 0 then Finset.univ else {1}

/-- The positive weights of the two labels. -/
private noncomputable def weight (x : Fin 2) : ℝ := if x = 0 then 1 / 8 else 1 / 16

/-- A chain of two vertices below the fixed root. -/
private def chain : RootedForest := .branch (.branch .empty .empty) .empty

example : chain.labelingMass adjacent weight 0 = 7 / 256 := by
  norm_num [chain, RootedForest.labelingMass, adjacent, weight, Fin.sum_univ_succ]

example : chain.labelingMass adjacent weight 0 ≤ 9 / 256 := by
  have hw (x : Fin 2) : 0 ≤ weight x := by
    fin_cases x <;> norm_num [weight]
  have hrow (x : Fin 2) : (∑ a ∈ adjacent x, weight a) ≤ 3 / 16 := by
    fin_cases x <;> norm_num [adjacent, weight, Fin.sum_univ_succ]
  have h := chain.labeling_mass_le_pow adjacent hw (by norm_num) hrow 0
  norm_num [chain, RootedForest.vertices] at h
  exact h

end QatlibTests.ClusterTreeRegression
