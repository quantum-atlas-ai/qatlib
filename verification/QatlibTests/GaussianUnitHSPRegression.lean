/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.UnitHSP13.OracleRecovery
import Qatlib.Papers.UnitHSP13.UnitArithmetic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.GaussianOracle.Straddle
open Qatlib.Concepts.GaussianOracle.WeightedWindow
open Qatlib.Papers.UnitHSP13.OracleRecovery
open Qatlib.Papers.UnitHSP13.UnitArithmetic

/-- Points two grid spacings apart already have zero overlap on every label. -/
example (j : ℤ) : amp 1 1 j * amp 1 3 j = 0 :=
  separated_amp 1 1 3 (by norm_num) (by norm_num) j

/-- The repeated signature cubes the original overlap. -/
example (u v : Fin 2 → ℝ) :
    overlap Finset.univ (copies 3 u) (copies 3 v) = (overlap Finset.univ u v) ^ 3 :=
  copies_overlap 3 u v

#print axioms basis_window_normalized
#print axioms copies_promise
#print axioms measurement_union_bound
#print axioms basis_from_reciprocal
#print axioms integerDilation_collision
#print axioms coordinates_from_recovered_basis
#print axioms field_spacing_bound
