/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QPrimality95.MainResults.QuantumPrimePower

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QPrimality95.MainResults.QuantumPrimePower

example : checkedQuotient 25 5 = some 5 := by decide

example : checkedQuotient 25 1 = none := by decide
