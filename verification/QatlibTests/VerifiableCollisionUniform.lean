/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.VerifiableAdv22.MainResults.Fourier.CollisionUniform
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.VerifiableAdv22.MainResults
open Qatlib.Papers.VerifiableAdv22.MainResults
open scoped BigOperators

namespace QatlibTests.VerifiableCollisionUniform

private noncomputable def biased : ProbDist Bool where
  prob b := if b then 3 / 4 else 1 / 4
  nonneg := by intro b; cases b <;> norm_num
  sum_one := by norm_num [Fintype.sum_bool]

example : collisionProb biased = 5 / 8 := by
  norm_num [collisionProb, biased, Fintype.sum_bool]

example : statDist biased (uniformProb Bool) ≤ 1 / 4 := by
  have h := stat_dist_uniform_le_of_collision_prob biased (ε := 1 / 4) (by norm_num)
    (by norm_num [collisionProb, biased, Fintype.sum_bool])
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    norm_num
  rw [hsqrt] at h
  exact h.trans_eq (by norm_num)

end QatlibTests.VerifiableCollisionUniform
