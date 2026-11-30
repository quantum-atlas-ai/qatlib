/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ProdFormula24.MainResults.WeakCouplingDerivatives
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Strict consumer for the THRIFT local error

Two real skew-symmetric generators rotate in different coordinate planes.
Their commutator has a nonzero entry, and the free generator is their sum.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace QatlibTests.ThriftDerivativesRegression

open Qatlib.Papers.ProdFormula24

/-- The infinitesimal rotation in the first coordinate plane. -/
private noncomputable def first : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- The infinitesimal rotation in the second coordinate plane. -/
private noncomputable def second : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 1; 0, -1, 0]

example :
    (deriv (deriv (thriftPair (first + second) first second (1 / 2))) 0 -
      deriv (deriv (fun t : ℝ =>
        exp (t • ((first + second) + (1 / 2 : ℝ) • first + (1 / 2 : ℝ) • second)))) 0) 0 2 =
      1 / 4 := by
  rw [thrift_pair_deriv2_sub_exact]
  norm_num [first, second, Matrix.mul_apply, Fin.sum_univ_succ]

end QatlibTests.ThriftDerivativesRegression
