/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PEPSPrep11.MainResults.ProjectiveReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.PepsProjectiveReadout

open Qatlib.Papers.PEPSPrep11.MainResults.ProjectiveReadout
open Qatlib.Papers.PEPSPrep11.MainResults.AlternatingMeasurement

example (m : ℕ) : failureFrom (1 : ℂ) 1 m (reject (1 : ℂ) 1) = 0 := by
  rw [alternating_failure_eq (1 : ℂ) 1 (by simp) (by simp)]
  simp [overlap, failProb]

example : failureFrom (1 : ℂ) 1 0 3 = 9 := by
  norm_num [failureFrom]

end QatlibTests.PepsProjectiveReadout
