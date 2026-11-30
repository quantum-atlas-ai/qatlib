/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GraphComp26.Resistances
import Mathlib.Tactic.NormNum

set_option warningAsError true

namespace QatlibTests.GraphCompositionRegression

open Qatlib.Papers.GraphComp26.Resistances

/-- Equal parallel branches split their unit current in two equal parts. -/
theorem parallel_unit_pair : parallelEnergy 1 1 (1 / 2) = 1 / 2 := by
  norm_num [parallelEnergy]

end QatlibTests.GraphCompositionRegression
