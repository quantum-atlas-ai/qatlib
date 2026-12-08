/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Mathlib.Tactic.NormNum.Basic
import Qatlib.Papers.VectorSqpt12.MainResults.KronDetSource

set_option autoImplicit false
set_option warningAsError true

open scoped Kronecker Matrix
open Qatlib.Papers.VectorSqpt12.MainResults

/-- The printed determinant product is unequal to the actual finite matrix determinant. -/
theorem source_product_is_false :
    (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠
    (((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).det *
      (1 : Matrix (Fin 2) (Fin 2) ℂ).det := by
  rw [printed_tensor_det_counterexample.1, printed_tensor_det_counterexample.2]
  norm_num

/-- The changed-coordinate tomography system has a unique vector for each observation. -/
example {I : Type*} [Fintype I] [DecidableEq I]
    (P Pinv U : Matrix I I ℂ) (W : Matrix (I × I) (I × I) ℂ)
    (hP : Pinv * P = 1) (hU : Uᴴ * U = 1) (hW : W * W = 1)
    (observed : I × I → ℂ) :
    ∃! coords : I × I → ℂ, ((Pinv ⊗ₖ Pᵀ) * W * (U ⊗ₖ (Uᴴ)ᵀ)).mulVec coords = observed :=
  sqpt_coords_unique P Pinv U W hP hU hW observed

#print axioms Matrix.det_kronecker
#print axioms printed_tensor_det_counterexample
#print axioms sqpt_coord_det
#print axioms sqpt_coords_unique
#print axioms source_product_is_false
