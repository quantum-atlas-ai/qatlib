/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LocAdiabSrch01.MainResults.ElapsedLocalSchedule

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.LocAdiabSrch01.MainResults.GapSchedule
open Qatlib.Papers.LocAdiabSrch01.MainResults

/-! A strict consumer checks that the two-item search crosses one half at half time. -/

example :
    elapsedLocalSchedule (1 / 10) 2 (localAdiabaticTime (1 / 10) 2 / 2) = 1 / 2 := by
  have h := elapsed_schedule_reflection (ε := 1 / 10) (N := 2)
    (by norm_num) (by norm_num) (localAdiabaticTime (1 / 10) 2 / 2)
  rw [show localAdiabaticTime (1 / 10) 2 - localAdiabaticTime (1 / 10) 2 / 2 =
    localAdiabaticTime (1 / 10) 2 / 2 by ring] at h
  linarith

#check elapsed_schedule_derivative
#check elapsed_local_schedule_guarantee
