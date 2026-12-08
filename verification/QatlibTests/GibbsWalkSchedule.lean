/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAnnealing07.MainResults.GibbsWalkSchedule

set_option warningAsError true

open Qatlib.Papers.QAnnealing07.MainResults

example (E : Bool → ℝ) (hE : ∀ i, 0 ≤ E i ∧ E i ≤ 2) :
    (3 / 4 : ℝ) ≤ (annealingOverlap E 1 (1 + 1 / 2)) ^ 2 := by
  convert annealing_overlap_sq_lower E 1 (1 / 2) 2 (by norm_num) (by norm_num) hE using 1
  norm_num

example (E : Bool → ℝ) (β δ : ℝ) : idealGibbsPass E β δ 0 = 1 := by
  simp [idealGibbsPass]

example (E : Bool → ℝ) (β δ : ℝ) :
    idealGibbsBranch E β δ false 0 = annealingReference E β false := rfl
