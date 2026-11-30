/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Data.Fin.VecNotation
import Qatlib.Papers.ExactSimon97.MainResults.TranscriptCount

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.SimonTranscriptCountRegression

open Qatlib.Papers.ExactSimon97.MainResults
open Qatlib.Papers.ExactSimon97.MainResults.TranscriptCount

/-- Two queries differing in the first coordinate. -/
private def queries : Fin 2 ↪ BoolVec 3 :=
  ⟨fun i => if i = 0 then ![0, 0, 0] else ![1, 0, 0], by decide⟩

/-- The transcript receives two distinct two-bit labels. -/
private def answers : Fin 2 ↪ BoolVec 2 :=
  ⟨fun i => if i = 0 then ![0, 0] else ![1, 1], by decide⟩

/-- The second-coordinate period allows two completions of the two remaining labels. -/
example : Nat.card (CompatibleOracle ![0, 1, 0] queries answers) = 2 :=
  card_compatibleOracle (by decide) queries answers (by decide)

/-- The third-coordinate period gives the same positive count. -/
example : Nat.card (CompatibleOracle ![0, 0, 1] queries answers) = 2 :=
  card_compatibleOracle (by decide) queries answers (by decide)

/-- The first-coordinate period is incompatible with the distinct answers. -/
example : IsEmpty (CompatibleOracle ![1, 0, 0] queries answers) :=
  isEmpty_compatibleOracle_of_difference queries answers (i := 1) (j := 0)
    (by decide) (by decide)

#print axioms card_compatibleOracle
#print axioms isEmpty_compatibleOracle_of_difference

end QatlibTests.SimonTranscriptCountRegression
