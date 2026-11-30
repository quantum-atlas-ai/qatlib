/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GridWalk16.MainResults.CardinalLocalization
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped Classical

namespace QatlibTests.CardinalGrid

open Qatlib.Papers.GridWalk16.MainResults.CardinalLocalization
open Qatlib.Papers.GridWalk16.MainResults

private def oneMove : Fin 1 → Bool × Bool := Fin.cons (false, true) Fin.elim0

example : coordinate (cardinalStep false) oneMove 1 = 1 := by
  change coordinate (cardinalStep false) (Fin.cons (false, true) Fin.elim0) (0 + 1) = 1
  rw [coordinate_cons]
  norm_num [cardinalStep, lineStep, coordinate]

example : coordinate (cardinalStep true) oneMove 1 = 0 := by
  change coordinate (cardinalStep true) (Fin.cons (false, true) Fin.elim0) (0 + 1) = 0
  rw [coordinate_cons]
  norm_num [cardinalStep, coordinate]

example : 1 - 2 / 745 ≤ uniformProb (CardinalLocalized (T := 1) 4) :=
  cardinal_grid_localization 1 (by norm_num) 4 (by norm_num)

end QatlibTests.CardinalGrid
