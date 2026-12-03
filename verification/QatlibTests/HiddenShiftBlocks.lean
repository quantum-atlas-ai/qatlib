/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.ShiftPgm.SolutionBlocks

/-! Consumers of the matrix-sum solution expansion in the fixed preprint. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.HiddenShiftBlocks

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address offset)
open Qatlib.Papers.GenHidShift05.ShiftPgm.FourierDensity (fourierCopies)
open Qatlib.Papers.GenHidShift05.ShiftPgm.SolutionBlocks
  (solutionVector solutionVector_eq_zero solutionExpansion fourierCopies_eq_solutionExpansion)
open Qatlib.Papers.GenHidShift05.MainResults (boxDot solCount)

/-- Frequency zero cannot have a nonzero dot product, so the paper's empty-fibre convention
returns the zero vector in this concrete block. -/
theorem zero_frequency_empty :
    solutionVector (M := 2) (fun _ : Fin 1 => (0 : ZMod 2)) 1 = 0 := by
  apply solutionVector_eq_zero
  unfold solCount
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun ⟨b, hb⟩ => ?_⟩
  have h : boxDot 2 2 1 (fun _ => 0) b = 0 := by simp [boxDot]
  exact one_ne_zero (hb.symm.trans h)

/-- The two-block oracle from the shift promise makes the solution-state mixture in Eq. (9)
when a copy is queried and its cyclic register is Fourier transformed. -/
theorem queried_solution_expansion :
    fourierCopies (offset (M := 2) (1 : ZMod 2)) 1 =
      solutionExpansion (M := 2) (k := 1) (1 : ZMod 2) := by
  apply fourierCopies_eq_solutionExpansion (1 : ZMod 2)
  · intro b hb x
    simp only [offset, mul_one, Nat.cast_add, Nat.cast_one]
    ring
  · intro a b hab
    simpa [offset] using hab

end QatlibTests.HiddenShiftBlocks
