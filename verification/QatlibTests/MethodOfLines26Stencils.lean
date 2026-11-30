/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MethodOfLines26.ParabolicBase.StencilFactorization
import Qatlib.Papers.MethodOfLines26.ParabolicBase.PeriodicStencil
import Mathlib.Tactic.NormNum

/-! # Centered convection–diffusion stencils on finite grids

These consumer checks use nonzero drift and three nodes, so the superdiagonal
and subdiagonal differ before similarity and the periodic corners are distinct.
-/

set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.MethodOfLines26.ParabolicBase.Source
open Qatlib.Papers.MethodOfLines26.ParabolicBase

example : simP 3 (1 / 2) * tridiagInterior 3 (1 / 2) * simPInv 3 (1 / 2) =
    DInterior 3 (1 / 2) * (DInterior 3 (1 / 2))ᵀ :=
  (dirichlet_diagonal_similarity 3 (α := 1 / 2) (by norm_num) (by norm_num)).trans
    (dirichlet_gram 3 (α := 1 / 2) (by norm_num) (by norm_num))

example : simP 3 (1 / 2) * tridiagBoundary 3 (1 / 2) * simPInv 3 (1 / 2) =
    DBoundary 3 (1 / 2) * (DBoundary 3 (1 / 2))ᵀ :=
  (neumann_diagonal_similarity 1 (α := 1 / 2) (by norm_num) (by norm_num)).trans
    (neumann_gram 1 (α := 1 / 2) (by norm_num) (by norm_num))

example :
    let A := simP 3 (1 / 2) * tridiagBoundary 3 (1 / 2) * simPInv 3 (1 / 2)
    A.PosSemidef ∧ ‖A‖ ≤ 4 :=
  neumann_stencil_spectral_bounds 1 (α := 1 / 2) (by norm_num) (by norm_num)

example : cyclicTridiag 3 (1 / 2) 0 2 = -(1 / 2) := by
  norm_num [cyclicTridiag, Fin.ext_iff]

example : ‖cyclicTridiag 3 (1 / 2)‖ ≤ 4 ∧
    ((1 / 2 : ℝ) • (cyclicTridiag 3 (1 / 2) + (cyclicTridiag 3 (1 / 2))ᵀ)).PosSemidef ∧
    ‖(1 / 2 : ℝ) • (cyclicTridiag 3 (1 / 2) + (cyclicTridiag 3 (1 / 2))ᵀ)‖ ≤ 4 :=
  periodic_stencil_spectral_bounds 0 (α := 1 / 2) (by norm_num) (by norm_num)
