/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.FiniteElements.MeshErrors

set_option warningAsError true

open Qatlib.Foundations.FiniteElements.MeshErrors
open scoped Matrix

example (u : Fin 3 → ℝ) :
    meshSpacing 3 / 3 * coefficientMass u ≤ assembledMass u :=
  (mass_stability u).1

example (i : Fin 3) :
    meshSpacing 3 ≤ (stiffness_hermitian 3).eigenvalues i :=
  (stiffness_spectrum_bounds 3 i).1

example (u : Fin 3 → ℝ) :
    meshSpacing 3 ^ 2 * coefficientMass u ≤ coefficientMass (stiffness 3 *ᵥ u) :=
  stiffness_residual_bound u
