/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TimePeriodic22.MainResults.SambeTranslation
import Mathlib.Data.ZMod.Basic

set_option warningAsError true

open Qatlib.Papers.TimePeriodic22

private def harmonic (d : ZMod 4) : Matrix (Fin 1) (Fin 1) ℤ :=
  fun _ _ => if d = 1 then 3 else 0

example : periodicSambe harmonic (3, 0) (0, 0) = 3 := by decide

example : (periodicSambe harmonic ^ 2) (2, 0) (0, 0) =
    (periodicSambe harmonic ^ 2) (0, 0) (2, 0) := by
  exact periodic_sambe_pow_invariant harmonic 2 2 (0, 0) (2, 0)

example : (periodicSambe harmonic ^ 2) (0, 0) (2, 0) = 9 := by decide
