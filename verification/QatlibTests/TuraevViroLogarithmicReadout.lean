/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TuraevViro10.MainResults.LogarithmicReadout

set_option warningAsError true

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.TuraevViro10.MainResults
open Qatlib.Papers.TuraevViro10.MainResults.ReadoutSampling

example (law : FinDist (Bool × Bool)) :
    0 < logarithmicShots (1 / 2) (1 / 4) ∧
    (logarithmicShots (1 / 2) (1 / 4) : ℝ) ≤ Real.log 16 / (1 / 2) + 1 := by
  obtain ⟨hK, hcost, _⟩ :=
    logarithmicReadout law (1 / 2) (1 / 4) (by norm_num) (by norm_num)
  refine ⟨hK, ?_⟩
  have heq : Real.log (4 / (1 / 4)) / (2 * (1 / 2 : ℝ) ^ 2) + 1 =
      Real.log 16 / (1 / 2) + 1 := by norm_num
  exact heq ▸ hcost
