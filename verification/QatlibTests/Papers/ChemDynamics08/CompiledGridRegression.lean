/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ChemDynamics08.MainResults.CompiledGrid

set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Papers.ChemDynamics08.MainResults

/-- Four interpreted passes of length one with zero evolution time have zero error and
charge twelve instructions after three steps. -/
theorem compiled_grid_zero_time_regression :
    let w : List (Operator 2 × ℕ) := [(1, 0)]
    ‖pfInterpret (gridWord 3 w w w w) - (1 : Operator 2)‖ ≤ 0 ∧
      (gridWord 3 w w w w).length = 12 := by
  let w : List (Operator 2 × ℕ) := [(1, 0)]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := 1
  let k : Fin 2 → ℝ := fun x => (x.val : ℝ)
  have hw : pfInterpret w = (1 : Operator 2) := by simp [w, pfInterpret]
  have hdiag : Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) = (1 : Operator 2) := by
    ext i j
    simp [Matrix.diagonal, Matrix.one_apply]
  have h := fourier_grid_simulation (by decide : 0 < (3 : ℕ)) U (1 : Operator 2)
    k k k k 0 0 0 0 w w w w (by norm_num) (by simp) (by norm_num) (by simp)
    (by simpa using hw.trans hdiag.symm) (by simpa [U] using hw)
    (by simpa using hw.trans hdiag.symm) (by simpa [U] using hw) (by simp)
  simpa [w] using h
