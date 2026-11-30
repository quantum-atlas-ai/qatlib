/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SchmidtV05.ApproxFibre
import Qatlib.Papers.SchmidtV05.OrderUnits
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.RelaxedPeriods.PhaseWindow
open Qatlib.Papers.SchmidtV05.ApproxFibre
open Qatlib.Papers.SchmidtV05.OrderUnits

/-- A full turn is ignored in the finite Fourier phase. -/
example : phase (1 : ℝ) = 1 := by
  simpa using phase_int 1

/-- A scaled basis error of one half moves to a coordinate error below one quarter. -/
example : |(13 / 2 : ℝ) / 4 - 3 / 2| < 1 / 4 :=
  unscale_error 4 (3 / 2) (13 / 2) (by norm_num) (by norm_num)

#print axioms fibreMass_bounds
#print axioms small_frequency_mass
#print axioms orderTorsion_finite
#print axioms factorization_from_basis
#print axioms freeCoordinates
#print axioms candidate_index
