/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.RecurGrover00.MainResults.RoundedPairedReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.RecurGrover00.MainResults Qatlib.Papers.RecurGrover00.MainResults

/-! A strict consumer checks the reference schedule with half-period exactly one step. -/

example : roundedHalfPeriod (Real.pi / 2) = 1 := by
  unfold roundedHalfPeriod
  rw [show Real.pi / (2 * (Real.pi / 2)) = 1 by field_simp [Real.pi_ne_zero]]
  apply (Nat.floor_eq_iff (by positivity)).mpr
  norm_num

example (β : ℝ) (η : QState (StateIndex (Fin 1) (Fin 2))) :
    QueryCount (RepeatCircuit (generalizedIteration β η) 3) = 3 := rfl

#check run_generalized_iterations
#check rounded_generalized_readout
