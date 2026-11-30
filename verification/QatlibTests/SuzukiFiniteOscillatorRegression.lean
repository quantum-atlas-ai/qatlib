/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TrotterSuzuki15.MainResults.FiniteOscillator

/-!
# Finite oscillator consumer

The cutoff at dimension three preserves the interior level and suppresses
the raising contribution at the highest level.
-/

set_option warningAsError true

open Qatlib.Papers.TrotterSuzuki15.MainResults

example : oscillatorEnergy (1 : Fin 3) = (3 : ℂ) / 2 := by
  rw [oscillator_energy_interior (1 : Fin 3) (by decide)]
  norm_num

example : oscillatorEnergy (2 : Fin 3) = (1 : ℂ) := by
  norm_num [oscillatorEnergy, raisingWeight]

#print axioms finite_oscillator_suzuki_word
