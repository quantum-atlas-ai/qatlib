/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAnnealing07.MainResults.DiscardedPhaseReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QAnnealing07.MainResults

/-! A strict consumer checks the zero-bit channel and a three-bit expansion. -/

example (W ρ : Matrix (Fin 2) (Fin 2) ℂ) : walkPowerAverage 1 W ρ = ρ := by
  simp [walkPowerAverage]

example : (binaryWalkMultiplicities 3).sum = 7 := by
  decide

#check discarded_phase_schedule_guarantee
