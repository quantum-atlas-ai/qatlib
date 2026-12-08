module

import Qatlib.Concepts.PolynomialCalc.FoldedSquares

/-! # Public consumer of the second-kind Chebyshev folding identity -/

set_option warningAsError true

open Polynomial Polynomial.Chebyshev Qatlib.Concepts.PolynomialCalc.FoldedSquares

example (n : ℕ) :
    (cosineSquare n).comp (X ^ 2) = (U ℚ (n : ℤ)) ^ 2 :=
  cosineSquare_comp_sq n
