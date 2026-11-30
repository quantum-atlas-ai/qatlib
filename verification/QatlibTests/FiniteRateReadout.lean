/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ThermalRate98.MainResults.FiniteRateReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ThermalRate98.MainResults

/-! A strict consumer checks repeated energies and the finite-window theorem. -/

example (β ħ T energy : ℝ) (overlap : ℂ) :
    integratedFluxEntry β ħ T energy energy overlap = 0 := by
  simp [integratedFluxEntry]

example (E : Fin 2 → ℝ) (cutoff : ℝ) :
    (retainedPairSchedule E cutoff).length = (retainedLevels E cutoff).card ^ 2 := by
  simp [retainedPairSchedule, pow_two]

#check finite_rate_readout_guarantee
