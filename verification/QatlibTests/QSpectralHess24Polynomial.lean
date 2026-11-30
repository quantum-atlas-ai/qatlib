/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSpectralHess24.MainResults.SpectralPolynomial
import Mathlib.Tactic.NormNum

/-! Check that the constant and quadratic terms cancel at a nonunit radius. -/

set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.QSpectralHess24.MainResults.Core
open Qatlib.Papers.QSpectralHess24.MainResults

namespace QatlibTests.QSpectralHess24Polynomial

/-- A scalar input with nonzero constant, linear and quadratic coefficients. -/
private def quadratic (x : Fin 1 → ℂ) : ℂ := 7 + 2 * x 0 + 5 * x 0 ^ 2

example : spectralFilter 3 2 quadratic (fun _ => 1) = 2 := by
  let c (j : ℕ) : ℂ := if j = 0 then 7 else if j = 1 then 2 else 5
  have h := spectral_filter_radial_polynomial (N := 3) (M := 3) (by decide) (by decide)
    (δ := 2) (by norm_num) quadratic (fun _ => 1) c
    (by
      intro z
      norm_num [quadratic, Finset.sum_range_succ, c])
  simpa [c] using h

end QatlibTests.QSpectralHess24Polynomial
