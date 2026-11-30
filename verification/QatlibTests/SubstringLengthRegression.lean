/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FineString22.LengthSearch

open Qatlib.Foundations.StringAccess.Substrings
open Qatlib.Papers.FineString22.LengthSearch

private def leftWord : Word Bool 3 := fun i => i == 1

private def rightWord : Word Bool 3 := fun i => i == 0

example : symbol leftWord 3 = none := rfl

example : lce leftWord rightWord 1 0 = 2 := by decide

example : lce leftWord rightWord 3 0 = 0 := rfl

example : search (fun d => decide (d ≤ 2)) 2 0 4 = (2, 2) := rfl
