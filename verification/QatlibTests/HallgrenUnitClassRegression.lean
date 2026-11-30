/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Hallgren05.IdealClasses
import Qatlib.Papers.Hallgren05.UnitLattice
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.FiniteLatticeIO.GridBounds
open Qatlib.Concepts.FiniteLatticeIO.RelationSmith
open Qatlib.Papers.Hallgren05.IdealClasses
open Qatlib.Papers.Hallgren05.UnitLattice

/-- Exact grid alignment is a special case of the inverse-grid error bound. -/
example : |(3 : ℝ) / (2 * 3) - 1 / 2| ≤ 1 / 3 :=
  frequency_error 2 3 3 (1 / 2) (by norm_num) (by norm_num) (by norm_num)

example : ((1, 3) : ℤ × ℤ) ∈ twistPeriods (3 : ℤ) ⊥ := by
  rw [first_one_iff]
  simp

/-- Positive diagonal factors describe ordinary modular residue coordinates. -/
example :
    (residues (fun _ : Fin 1 => 3) (AddEquiv.refl _)
      (Multiplicative.ofAdd (fun _ => (7 : ℤ)))).toAdd 0 = 1 := by decide

#print axioms probability_from_counts
#print axioms integral_pairing_iff
#print axioms tableBits_le
#print axioms regulator_precision
#print axioms first_one_from_basis
#print axioms class_output
