/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GroverArbAmp98.MainResults.RoundedPeakReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GroverArbAmp98.MainResults

/-! A strict consumer checks a half-integer tie and a three-step query word. -/

example : roundedPeakSteps (3 / 2) = 2 := by
  unfold roundedPeakSteps
  rw [show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num]
  norm_num

example : QueryCount (RepeatCircuit (arbitraryIteration 1 3) 3) = 3 := rfl

#check run_arbitrary_iterations
#check rounded_peak_query_readout
