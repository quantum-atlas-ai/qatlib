/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ZeroSumGibbs23.MainResults.SampledMirrorDescent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Sampled mirror descent on an asymmetric two-action game

The history alternates both sampled actions. The first column sample already
makes the row player's next Gibbs strategy nonuniform.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset
open scoped BigOperators
open Qatlib.Papers.ZeroSumGibbs23.MainResults.Model
open Qatlib.Papers.ZeroSumGibbs23.MainResults.MirrorCore
open Qatlib.Papers.ZeroSumGibbs23.MainResults.SampledMirrorDescent

noncomputable section

namespace QatlibTests.ZeroSumGibbsMirrorDescent

private def game : Matrix (Fin 2) (Fin 2) ℝ := !![1, -(1 / 2); -1, 1 / 4]

private def rows (t : ℕ) : Fin 2 := if t % 2 = 0 then 0 else 1

private def cols (t : ℕ) : Fin 2 := if t % 2 = 0 then 1 else 0

/-- The asymmetric two-action game has every payoff in `[-1,1]`. -/
private theorem game_bounded : MaxEntryBound game 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [game]

example :
    Real.log (gibbsZ (fun i : Fin 2 => (![0, 1] : Fin 2 → ℝ) i +
      (1 / 4 : ℝ) * rowGain game cols 0 i)) - Real.log (gibbsZ ![0, 1]) ≤
      (1 / 4 : ℝ) * meanGain (gibbsP ![0, 1]) (rowGain game cols 0) +
        (1 / 4 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 2 :=
  log_partition_step (by decide) ![0, 1] (rowGain game cols 0) (1 / 4)
    (by norm_num) (fun i => game_bounded i (cols 0))

example :
    (∑ t ∈ range 4, (rowGain game cols t 1 -
      meanGain (gainStrategy (1 / 4) (rowGain game cols) t) (rowGain game cols t))) ≤
      Real.log 2 / (1 / 4) + 4 * (1 / 4 : ℝ) * (1 : ℝ) ^ 2 / 2 :=
  cumulative_regret (by decide) (by norm_num) (by norm_num) (rowGain game cols) 4
    (fun t _ i => game_bounded i (cols t)) 1

example :
    ApproxNE game
      (2 * Real.log ((2 : ℝ) * 2) / ((1 / 16) * 128) + 5 * (1 / 16) +
        (∑ t ∈ range 128, mirrorResidual game (1 / 16) rows cols t) / 128)
      (avgVec fun t : Fin 128 => gainStrategy (1 / 16) (rowGain game cols) t)
      (avgVec fun t : Fin 128 => gainStrategy (1 / 16) (colGain game rows) t) :=
  sampled_mirror_duality_gap game (by decide) (by decide) game_bounded
    (by norm_num) (by decide) rows cols

example : gainStrategy (1 / 16) (rowGain game cols) 1 0 <
    gainStrategy (1 / 16) (rowGain game cols) 1 1 := by
  unfold gainStrategy gibbsP
  apply div_lt_div_of_pos_right _ (gibbsZ_pos _ (by decide))
  rw [Real.exp_lt_exp]
  norm_num [gainScores, rowGain, cols, game]

private def actual : Fin 2 → ℝ := ![3 / 4, 1 / 4]
private def auxiliary : Fin 2 → ℝ := ![1 / 4, 3 / 4]
private def sampled : Fin 2 → ℝ := ![7 / 10, 3 / 10]

example :
    (∑ j, sampled j * meanGain (fun i => auxiliary i - actual i)
      (fun i => rowSum game actual i - game i j)) +
    (∑ i, sampled i * meanGain (fun j => auxiliary j - actual j)
      (fun j => -colSum game actual j + game i j)) ≤ 4 * (1 / 10) := by
  have ha : IsDist actual := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [actual]
    · norm_num [actual, Fin.sum_univ_two]
  have hb : IsDist auxiliary := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [auxiliary]
    · norm_num [auxiliary, Fin.sum_univ_two]
  have hs : IsDist sampled := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [sampled]
    · norm_num [sampled, Fin.sum_univ_two]
  have he : l1Norm (fun i => actual i - sampled i) ≤ 1 / 10 := by
    norm_num [l1Norm, actual, sampled, Fin.sum_univ_two]
  exact mean_mirror_residual_le game game_bounded ha hb hs ha hb hs he he

end QatlibTests.ZeroSumGibbsMirrorDescent
