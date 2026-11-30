/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BoolHidShift11.RankGrowth.FixedRecovery

set_option warningAsError true

open Qatlib.Papers.BoolHidShift11.RankGrowth

/-- A single informative equation identifies the one-bit shift with answer one. -/
theorem fixedRecoverySingleBit :
    recoverShift (n := 1) (shots := 1) (fun _ => (true, fun _ => true)) =
      some (fun _ => true) := by
  decide +kernel
