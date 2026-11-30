/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ProjectorQAOA26.LogicalRU.PreparationLedger

open Qatlib.Papers.ProjectorQAOA26

private def stages : List LogicalStage :=
  [⟨1, 2, .fixed 3⟩, ⟨2, 5, .learned 7⟩, ⟨1, 4, .learned 9⟩]

/- The fixed stage is followed by two learned stages. Initial cost 5 is replayed
   with multiplicity 5 × 3, while terminal validation costs 11 only once. -/
example : perShotCost 5 11 stages = 246 := by decide

example : perShotCost 5 11 stages = perShotCost 0 11 stages + 75 := by
  exact perShotCost_initial_charge 5 11 stages

example : perShotCost 5 11 [] = 16 := by decide
