/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QComplexity97.UnitaryCompile.NearUnitaryRows

open Qatlib.Papers.QComplexity97.PrecisionModel (one_opNorm)
open Qatlib.Papers.QComplexity97.UnitaryCompile (conjugateRow near_unitary_row_bounds)
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false
set_option warningAsError true

/-- The doubled identity uses a nonzero perturbation and attains the upper row bound. -/
theorem doubled_identity_row_bounds :
    ‖conjugateRow ((1 : Matrix (Fin 2) (Fin 2) ℂ) + 1) 0‖ = 2 ∧
      ‖conjugateRow ((1 : Matrix (Fin 2) (Fin 2) ℂ) + 1) 0‖ ≤ 1 + 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0
  have hrow : conjugateRow ((1 : Matrix (Fin 2) (Fin 2) ℂ) + 1) 0 = e + e := by
    simp [conjugateRow, e, _root_.add_apply]
  have hnorm : ‖e + e‖ = 2 := by rw [← two_smul ℝ e, norm_smul, he, mul_one, Real.norm_of_nonneg (by norm_num)]
  refine ⟨hrow ▸ hnorm, ((near_unitary_row_bounds _ 1 (one_mem _) 1 ?_).1 0).2⟩
  rw [add_sub_cancel_right, one_opNorm]
