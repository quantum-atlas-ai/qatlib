/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FermEigState17.MainResults.CollisionPostselection

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.FermEigState17.MainResults.CollisionPostselection

example : acceptance 4 2 = 3 / 4 := by
  rw [acceptance_eq]
  norm_num [Nat.descFactorial]

example : 1 / 2 < acceptance 4 2 := half_lt_acceptance 4 2 (by decide) (by decide)
