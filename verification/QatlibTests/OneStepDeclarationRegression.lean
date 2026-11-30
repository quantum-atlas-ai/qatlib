/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SeqQsdJeong26.Consistency.OneStepDeclaration
import Mathlib.Tactic.NormNum

open Qatlib.Papers.SeqQsdJeong26.Approximation (observationMass)
open Qatlib.Papers.SeqQsdJeong26.Consistency
  (greatestHypothesisScore oneStepPosteriorSuccess one_step_success_eq_joint_max)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

private noncomputable def prior (i : Fin 2) : ℝ :=
  if i = 0 then 1 / 3 else 2 / 3

private noncomputable def likelihood (o : Fin 3) (i : Fin 2) : ℝ :=
  if o.val = i.val then 1 else 0

example : observationMass prior (likelihood 2) = 0 := by
  norm_num [observationMass, prior, likelihood, Fin.sum_univ_two]

example : oneStepPosteriorSuccess prior likelihood =
    ∑ o, greatestHypothesisScore (fun i => prior i * likelihood o i) := by
  apply one_step_success_eq_joint_max
  · intro i
    unfold prior
    split <;> norm_num
  · intro o i
    unfold likelihood
    split <;> norm_num
