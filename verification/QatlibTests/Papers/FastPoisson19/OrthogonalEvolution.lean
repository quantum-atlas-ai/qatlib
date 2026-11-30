/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FastPoisson19.SineTransform.OrthogonalEvolution

set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Papers.FastPoisson19.DirichletModes
open Qatlib.Papers.FastPoisson19.SineTransform

example : (sineTransform 4)ᵀ * sineTransform 4 = 1 :=
  sineTransform_orthogonal 4 (by decide)

example (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • (matrix 4).map Complex.ofRealHom) =
      (sineTransform 4).map Complex.ofRealHom *
        Matrix.diagonal (fun j => NormedSpace.exp (Complex.I * (t : ℂ) *
          Complex.ofRealHom (value 4 j))) *
        (sineTransform 4).map Complex.ofRealHom :=
  sineTransform_exponential 4 (by decide) (Complex.I * (t : ℂ))
