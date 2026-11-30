/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PrimalityOrd17.MainResults.ScreenedRetries

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.PrimalityOrd17.MainResults.ScreenedRetries

example : run 15 (fun _ => none) [3, 2] = (some (.factor 3), 0) := by decide

example : run 7 (fun _ => some 6) [2, 3, 4] = (some (.prime 3), 1) := by decide
