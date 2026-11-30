/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LowQubitNfs17.SieveCost

set_option warningAsError true

open Qatlib.Papers.LowQubitNfs17

example (bound a b : ℕ) : Smooth bound (a * b) ↔ Smooth bound a ∧ Smooth bound b :=
  smooth_mul_iff bound a b

example (β δ ε : ℝ) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (h : EnoughRelations β δ ε) : 8 / 3 ≤ timeExponent β ε ^ 3 :=
  time_exponent_cube_ge β δ ε hβ hδ hε h

example (β : ℝ) (hβ : 0 < β) (hcube : β ^ 3 = 1 / 3) :
    EnoughRelations β (2 * β) (3 * β / 2) ∧ timeExponent β (3 * β / 2) ^ 3 = 8 / 3 :=
  balanced_parameters_attain β hβ hcube
