/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DiagPowerBQP06.MainResults.ClockConstruction

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.DiagPowerBQP06.MainResults
open Qatlib.Papers.DiagPowerBQP06.MainResults.Hardness (E0moment E1moment)

example (U : ZMod 3 → Matrix (Fin 2) (Fin 2) ℝ) (ψ : Fin 2 → ℝ)
    (hU : ∀ t, U t * (U t).transpose = 1) :
    (symmetricClock U).IsSymm ∧ ‖symmetricClock U‖ ≤ 1 ∧
      forwardClock U * (forwardClock U).transpose = 1 ∧
      ((forwardClock U) ^ 3).mulVec (atClock 0 ψ) =
        atClock 0 ((U 2).mulVec ((U 1).mulVec ((U 0).mulVec ψ))) :=
  ⟨symmetric_clock_isSymm U, symmetric_clock_norm_le_one U hU,
    forward_clock_mul_transpose U hU, forward_clock_lap U ψ⟩

example (p : ℝ) (hp : 2 / 3 ≤ p) :
    (1 - p / 2) * E0moment 3 27 + p / 2 * E1moment 3 27 <
      11 / (24 * (3 : ℝ)) - 1 / (24 * (3 : ℝ)) := by
  have h := copy_clock_rational_gap 3 (by decide) (by decide) p
  exact h.2 hp
