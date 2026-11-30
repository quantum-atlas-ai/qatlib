/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OrderedList07.MainResults.TwoSidedRecovery

set_option warningAsError true

namespace QatlibTests.Papers.OrderedList07

open Qatlib.Papers.OrderedList07.MainResults.TwoSidedRecovery
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open scoped BigOperators

/-- A heavy center strictly to the left of the truth yields a crossing. -/
example :
    ∃ pr ∈ nearbyPairs (4 : Fin 5) 2,
      (1 : ℝ) * (2 : ℝ) * (if pr.2 = 0 then 1 else 0) ≤
        (if pr.1 = 0 then 1 else 0) := by
  apply outside_heavy_crossing (4 : Fin 5) 0 2 (by decide) 1 (by norm_num)
    (fun i => if i = 0 then 1 else 0)
  · intro i
    split_ifs <;> norm_num
  · simp
  · unfold OutsideWindow
    decide
  · simp

/-- A heavy center strictly to the right of the truth also yields a crossing. -/
example :
    ∃ pr ∈ nearbyPairs (0 : Fin 5) 2,
      (1 : ℝ) * (2 : ℝ) * (if pr.2 = 4 then 1 else 0) ≤
        (if pr.1 = 4 then 1 else 0) := by
  apply outside_heavy_crossing (0 : Fin 5) 4 2 (by decide) 1 (by norm_num)
    (fun i => if i = 4 then 1 else 0)
  · intro i
    split_ifs <;> norm_num
  · simp
  · unfold OutsideWindow
    decide
  · simp

/-- A one-cell continuation is exact and uses zero charged transitions at zero fuel. -/
example : expectedCost (recoverAfterLearning (n := 1) (by decide) 0
    (3 / 4) (1 / 2) (fun _ => 1) 0 (fun _ => ret (some 0))) ≤ 0 := by
  simpa using (recovery_failure_and_cost (n := 1) (by decide) 0
    (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    1 (by decide) (fun _ => 1) (fun _ => by norm_num) (by simp)
    0 (fun _ => ret (some 0)) 0 0
    (fun _ _ => by rw [event_ret_zero _ (by simp)])
    (fun _ => by simp)).2

end QatlibTests.Papers.OrderedList07
