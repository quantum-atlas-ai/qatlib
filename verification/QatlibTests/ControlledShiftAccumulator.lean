/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShorElliptic03.MainResults.ControlledShiftAccumulator
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.ShorElliptic03.MainResults

/-! Strict consumers check the two-register ledger and the empty schedule. -/

example (ψ : QState (ScalarControls 2 × ZMod 5)) (b : ScalarControls 2) :
    GateCount (accumulatorWord (binaryShiftSchedule 2 (1 : ZMod 5) 2)) = 4 ∧
      QueryCount (accumulatorWord (binaryShiftSchedule 2 (1 : ZMod 5) 2)) = 0 :=
  (binary_shift_accumulator (1 : ZMod 5) 2 ψ b 0).2.2

example (ψ : QState (ScalarControls 0 × ZMod 5)) :
    Run 1 (accumulatorWord (binaryShiftSchedule 0 (1 : ZMod 5) 2)) ψ = ψ := rfl

#check binary_shift_accumulator
