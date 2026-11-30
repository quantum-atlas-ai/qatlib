/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LinearSystems09.UniformHHL.SignedFlagRetries

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.LinearSystems09.UniformHHL

/-! A strict consumer checks that two half-success trials retain the conditional event law. -/

example : signedFirstFlagEventMass (1 / 2) (1 / 3) 2 = 1 / 4 := by
  rw [signed_first_flag_event_mass]
  norm_num

example (p q : ℝ) : signedFirstFlagEventMass p q 0 = 0 := rfl

#check signed_uniform_hhl_capped_readout
