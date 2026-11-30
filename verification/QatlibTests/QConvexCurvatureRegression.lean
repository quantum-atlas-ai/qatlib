/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QConvexOpt18.MainResults.AveragedCurvature
import Mathlib.Tactic.NormNum

/-!
# Consumer checks for box-averaged curvature

The two-coordinate objective has a kink at the center in the first coordinate.
A positive stencil step crosses the kink while the other coordinate is flat.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set
open scoped BigOperators

namespace QatlibTests.QConvexCurvatureRegression

open Qatlib.Papers.QConvexOpt18

/-- A translated absolute value in the first coordinate of a two-dimensional box. -/
private noncomputable def objective (z : Fin 2 → ℝ) : ℝ := |z 0 - 1|

/-- Taking the absolute value and projecting onto one coordinate cost at most one. -/
private theorem objective_lipschitz : LipschitzWith 1 objective := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simp only [NNReal.coe_one, one_mul, objective]
  calc
    dist |z 0 - 1| |w 0 - 1| ≤ dist (z 0 - 1) (w 0 - 1) := by
      simpa only [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (z 0 - 1) (w 0 - 1)
    _ = dist (z 0) (w 0) := by simp
    _ ≤ dist z w := dist_le_pi_dist _ _ 0

example :
    (∫ z in (univ.pi fun _ : Fin 2 => Ioc (0 : ℝ) 2),
      ∑ i, coordinateLaplacian objective (1 / 2) i z) / 4 ≤ 2 := by
  convert average_box_laplacian_le_of_lipschitzOn objective
    (fun _ => 1) (r := 1) (h := 1 / 2) (by norm_num) (by norm_num)
    objective_lipschitz.lipschitzOnWith using 1 <;> norm_num

example : coordinateLaplacian objective (1 / 2) 0 (fun _ => 1) = 4 := by
  norm_num [coordinateLaplacian, objective]

end QatlibTests.QConvexCurvatureRegression
