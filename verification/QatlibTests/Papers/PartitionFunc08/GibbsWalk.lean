/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PartitionFunc08.MainResults.GibbsWalk

set_option warningAsError true

open Matrix
open Qatlib.Papers.PartitionFunc08.MainResults.GibbsWalk

namespace QatlibTests.Papers.PartitionFunc08.GibbsWalk

/-- The deterministic chain that exchanges the two configurations. -/
private def flip : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun x y => if x = y then 0 else 1

/-- Each row of the exchange chain has mass one. -/
private theorem flip_stochastic : flip ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  refine ⟨fun x y => ?_, ?_⟩
  · change 0 ≤ if x = y then (0 : ℝ) else 1
    split_ifs <;> norm_num
  · funext x
    fin_cases x <;> simp [Matrix.mulVec, dotProduct, flip, Fin.sum_univ_two]

/-- With constant zero energy the exchange chain has the same joint amplitude in each direction. -/
example : walk flip *ᵥ state (fun _ => 0) 0 flip = state (fun _ => 0) 0 flip := by
  apply walk_stationary _ _ _ flip_stochastic
  intro x y
  simp [Qatlib.Papers.PartitionFunc08.MainResults.StatePreparation.gibbsWeight, flip, eq_comm]

/-- The position measurement of the exchange chain is uniform at inverse temperature zero. -/
example : (∑ y, Complex.normSq (state (fun _ => 0) 0 flip (0, y))) = 1 / 2 := by
  rw [state_marginal _ _ _ flip_stochastic]
  norm_num [gibbsProbability, Fin.sum_univ_two,
    Qatlib.Papers.PartitionFunc08.MainResults.StatePreparation.gibbsPartition,
    Qatlib.Papers.PartitionFunc08.MainResults.StatePreparation.gibbsWeight]

end QatlibTests.Papers.PartitionFunc08.GibbsWalk
