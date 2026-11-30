/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QGradient20.Polynomial.PolynomialInput

set_option warningAsError true

namespace QatlibTests

open Qatlib.Papers.QGradient20.Polynomial
open Qatlib.Papers.QGradient20.DressedUpdate
open Qatlib.Papers.QGradient20

example (x : Fin 1 → ℝ) (h : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 2) :
    objective (polynomialCoefficientMatrix 1 (MvPolynomial.X 0) h) (homogeneousInput x) = x 0 := by
  rw [polynomial_coefficient_matrix_evaluates, MvPolynomial.eval_X]

example (x : Fin 1 → ℝ) (h : (MvPolynomial.C 7 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 0) :
    objective (polynomialCoefficientMatrix 0 (MvPolynomial.C 7) h) (homogeneousInput x) = 7 := by
  rw [polynomial_coefficient_matrix_evaluates, MvPolynomial.eval_C]

end QatlibTests
