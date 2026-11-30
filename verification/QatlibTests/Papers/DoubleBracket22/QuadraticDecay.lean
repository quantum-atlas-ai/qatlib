/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DoubleBracket22.MainResults.QuadraticDecay
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option autoImplicit false

open Matrix Filter Asymptotics
open scoped Topology
open Qatlib.Papers.DoubleBracket22.MainResults.Model
open Qatlib.Papers.DoubleBracket22.MainResults

private def J : Mat 2 := !![1, 1; 1, 2]

private theorem J_hermitian : Jᴴ = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.conjTranspose_apply]

example : (fun s : ℝ => hsNormSq (offDiag (dbiStep diagPart J s)) -
    hsNormSq (offDiag J) - s * (-2 * hsNormSq (canonicalBracket J))) =O[𝓝 (0 : ℝ)]
      (fun s => s ^ 2) :=
  corollary3_canonical_quadratic_remainder J J_hermitian
