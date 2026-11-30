/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QCombine25.BlockCosts
import Mathlib.Tactic.NormNum

set_option warningAsError true

namespace QatlibTests.QuantumCombineRegression

open Qatlib.Concepts.PlanarOutput.PlanarAccess

/-- A vertical tie does not supply the strict dominance needed for pruning. -/
theorem vertical_tie_survives : ¬ Dominates (0, 1) (0, 0) := by
  norm_num [Dominates]

end QatlibTests.QuantumCombineRegression
