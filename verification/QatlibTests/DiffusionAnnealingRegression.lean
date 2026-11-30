/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumAnneal94.LennardJones
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.ImaginaryFlow.DiffusionAnneal
open Qatlib.Papers.QuantumAnneal94.LennardJones

/-- Positive imaginary time amplifies the lower-potential walker population. -/
example : 1 < branchFactor 2 1 1 :=
  one_lt_branchFactor (by norm_num) (by norm_num)

/-- A positive gap suppresses the higher mode even when the reference energy is above both. -/
example : modeFactor 4 9 1 / modeFactor 2 9 1 ≤ Real.exp (-1) :=
  modeFactor_ratio_le_exp_neg_one (gap := 2) (by norm_num) (by norm_num) (by norm_num)

/-- At the reference length the two inverse powers of the reduced pair potential coincide. -/
example : reducedPairPotential 1 = 0 := by
  norm_num [reducedPairPotential]

#print axioms diffusionRhs_eq_shifted_action
#print axioms modeFactor_ratio_le_exp_neg_one
#print axioms quantumScale_sq_half
