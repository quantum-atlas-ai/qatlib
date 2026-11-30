/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MUBSixOpenAI26.SeedCover.HorizontalPhases
import Mathlib.Tactic.NormNum

/-!
# Horizontal phase checks

Centering the identity retains a nonzero diagonal entry, and changing the
representative by three turns preserves its complex phase.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.MUBSixOpenAI26.SeedCover

/-- The centered identity has diagonal entry five sixths. -/
example : doubleCenter (1 : PhaseMatrix) 0 0 = 5 / 6 := by
  have hrow (i : Fin 6) : ∑ j, (1 : PhaseMatrix) i j = 1 := by
    simp [Matrix.one_apply]
  have hcol (j : Fin 6) : ∑ i, (1 : PhaseMatrix) i j = 1 := by
    simp [Matrix.one_apply]
  norm_num [doubleCenter, rowMean, columnMean, grandMean, hrow, hcol]

/-- Integer shifts are invisible for arbitrary real phases. -/
example (t : ℝ) : turnPhase (t + ((3 : ℤ) : ℝ)) = turnPhase t :=
  turn_phase_add_int t 3
