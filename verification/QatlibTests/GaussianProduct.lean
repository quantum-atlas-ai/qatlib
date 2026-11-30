/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QChemistry14.SpatialModel.SphericalGaussian
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.QChemistry14.SpatialModel

private def A : Fin 3 → ℝ := ![0, 0, 0]
private def B : Fin 3 → ℝ := ![2, 0, 0]

example : productCenter 1 3 A B 0 = 3 / 2 := by
  norm_num [productCenter, A, B]

example (x : Fin 3 → ℝ) :
    sphericalGaussian 1 A x * sphericalGaussian 3 B x =
      Real.exp (-3) * sphericalGaussian 4 (productCenter 1 3 A B) x := by
  convert spherical_gaussian_product (a := 1) (b := 3) (by norm_num) (by norm_num) A B x using 1
  norm_num [distanceSq, Fin.sum_univ_three, A, B]
