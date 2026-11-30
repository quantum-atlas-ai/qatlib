/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QRegression16.MainResults.TruncatedReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.TruncatedRegression

open Matrix
open Qatlib.Papers.QRegression16.MainResults.SourceModel
open Qatlib.Papers.QRegression16.MainResults.TruncatedReadout

private noncomputable def spectrum : Fin 1 → ℝ := fun _ => 1 / 4
private def unitVector : Fin 1 → ℝ := fun _ => 1
private def unitMatrix : Matrix (Fin 1) (Fin 1) ℝ := 1
private def omitted : Finset (Fin 1) := {0}

example :
    predictionFromSVD spectrum unitMatrix unitMatrix unitVector unitVector -
        predictionFromSVD (retainedSpectrum omitted spectrum)
          unitMatrix unitMatrix unitVector unitVector = 4 := by
  rw [prediction_difference]
  norm_num [omitted, spectrum, unitMatrix, unitVector]

example : plusWeight (fun _ : Fin 1 => (1 : ℝ)) (fun _ => -1) = 0 := by
  norm_num [plusWeight]

end QatlibTests.TruncatedRegression
