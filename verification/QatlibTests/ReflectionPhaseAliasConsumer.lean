/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.AmplitudeCore.SquaredReadout.ReflectionPhaseAlias

open Qatlib.Concepts.AmplitudeCore.SquaredReadout

-- The same squared readout has two distinct, branch-dependent inverses.
example :
    phaseCosine (1 / 4) ^ 2 = phaseCosine (3 / 4) ^ 2 ∧
    (1 - Real.sqrt (phaseCosine (1 / 4) ^ 2)) / 2 = 1 / 4 ∧
    (1 + Real.sqrt (phaseCosine (1 / 4) ^ 2)) / 2 = 3 / 4 := by
  have h := (squared_readout_eq_iff (1 / 4) (3 / 4)).mpr (Or.inr (by norm_num))
  refine ⟨h, squared_readout_recover_low (by norm_num), ?_⟩
  rw [h]
  exact squared_readout_recover_high (by norm_num)
