/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QRegression21.MainResults.FrankWolfeCurvature
import Mathlib.Tactic.NormNum

open Qatlib.Papers.QRegression21.MainResults.LossEstimation (hessianForm)
open Qatlib.Papers.QRegression21.MainResults
  (leastSquaresCurvature leastSquaresCurvature_le_eight leastSquaresRemainder
    leastSquares_remainder_eq_hessian)

set_option autoImplicit false
set_option warningAsError true

example : leastSquaresCurvature (fun _ _ : Fin 1 => 1) (fun _ => 0) ≤ 8 := by
  apply leastSquaresCurvature_le_eight
  intro i j
  norm_num

example : leastSquaresRemainder (fun _ _ : Fin 1 => 1) (fun _ => 0) (fun _ => -1)
    (fun _ => 1) (1 / 2) = 8 := by
  rw [leastSquares_remainder_eq_hessian _ _ _ _ _ (by norm_num)]
  norm_num [hessianForm, Fin.sum_univ_one]
