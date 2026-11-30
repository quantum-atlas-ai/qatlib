/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NANDTrees15.MainResults.WinningFault

/-!
# Winning-path consumer

The depth-two instances force exactly one fault for the winning player on some
or all paths, while the losing player has no admissible paths.
-/

set_option warningAsError true

open Qatlib.Papers.NANDTrees15.MainResults
open Qatlib.Papers.NANDTrees15.MainResults

private def aWins : Instance 1 := .node4 (.leaf true) (.leaf true) (.leaf false) (.leaf true)

private def bWins : Instance 1 := .node4 (.leaf true) (.leaf false) (.leaf false) (.leaf false)

example : faultPathsA aWins = [1, 1] ∧ faultPathsB aWins = [] := by decide

example : faultPathsA bWins = [] ∧ faultPathsB bWins = [1, 0, 0] := by decide

example : choiceComplexity aWins ≤ winningFaultComplexity aWins :=
  choice_le_winning_fault_complexity aWins

#print axioms choice_le_winning_fault_complexity
