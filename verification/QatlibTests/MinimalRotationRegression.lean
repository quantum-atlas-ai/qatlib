/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MinRotate23.Candidates

open Qatlib.Foundations.CyclicWords.Comparison

private def periodic (i : Fin 4) : ℕ := i.val % 2

example : cyclicPrefix periodic 3 3 1 = 0 := rfl

example : lcp (rotation periodic 0) (rotation periodic 2) = 4 := by decide

example : preferredByPrefix periodic 0 2 = true := by decide

example : preferredByPrefix periodic 2 0 = false := by decide

example : preferredByPrefix periodic 1 0 = false := by decide
