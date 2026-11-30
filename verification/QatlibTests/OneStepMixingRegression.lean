/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QActiveLearn14.ClassicalAgent.OneStepMixing
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum

open Matrix
open Qatlib.Papers.QActiveLearn14.ClassicalAgent
  (reflectingKernel reflectingKernel_one_step reflectingKernel_rank_one)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

private noncomputable def biasedActions (i : Fin 2) : ℝ :=
  if i = 0 then 1 / 3 else 2 / 3

example : reflectingKernel biasedActions *ᵥ Pi.single 1 (1 : ℝ) = biasedActions := by
  apply reflectingKernel_one_step
  exact Fintype.sum_pi_single' _ _

example : (reflectingKernel biasedActions).rank = 1 := by
  apply reflectingKernel_rank_one
  norm_num [biasedActions, Fin.sum_univ_two]
