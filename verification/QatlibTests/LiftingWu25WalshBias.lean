/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LiftingWu25.DenseLift.WalshBias
import Mathlib.Tactic.NormNum

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.LiftingWu25.ProtocolSetup
open Qatlib.Papers.LiftingWu25.DenseLift

set_option warningAsError true

namespace QatlibTests.LiftingWu25WalshBias

private theorem sum_one_bit (f : Lambda 1 → ℝ) :
    (∑ x, f x) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm f, Fintype.sum_bool]
  exact add_comm _ _

private noncomputable def biased : FinDist (Lambda 1) where
  prob x := if x 0 then 2 / 3 else 1 / 3
  nonneg x := by cases hx : x 0 <;> norm_num [hx]
  sum_one := by rw [sum_one_bit]; norm_num

private noncomputable def uniform : FinDist (Lambda 1) where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by rw [sum_one_bit]; norm_num

example : gadgetOutcomeMass biased uniform true = 1 / 3 := by
  simp only [gadgetOutcomeMass, sum_one_bit, biased, uniform]
  norm_num [gadget, Fin.sum_univ_one]

example (z : Bool) :
    |gadgetOutcomeMass biased uniform z - 1 / 2| ≤ Real.sqrt (2 / 3) / 2 := by
  have hp : ∀ x, biased.prob x ≤ 2 / 3 := by
    intro x
    cases hx : x 0 <;> norm_num [biased, hx]
  have hq : ∀ y, uniform.prob y ≤ 1 / 2 := fun _ ↦ le_rfl
  convert gadget_outcome_mass_deviation_le biased uniform hp hq z using 1
  norm_num

end QatlibTests.LiftingWu25WalshBias
