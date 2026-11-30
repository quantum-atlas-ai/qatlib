/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.KForrelation20.MainResults.UniformInputMoment
import Mathlib.Tactic.NormNum.RealSqrt

set_option warningAsError true
set_option autoImplicit false
open scoped BigOperators
open Qatlib.Papers.KForrelation20.MainResults
open Qatlib.Papers.KForrelation20.MainResults

private noncomputable def walshTwo (i j : Fin 2) : ℝ :=
  if i = 1 ∧ j = 1 then -Real.sqrt (1 / 2) else Real.sqrt (1 / 2)

private theorem walshTwo_sq (i j : Fin 2) : walshTwo i j ^ 2 = (2 : ℝ)⁻¹ := by
  by_cases h : i = 1 ∧ j = 1
  · rw [walshTwo, ite_eq_left h, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · rw [walshTwo, ite_eq_right h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num

example : ∑ z : Fin 3 → Fin 2 → Bool, forrK 3 walshTwo z ^ 2 = 32 := by
  have h := uniform_forrK_sum_sq (k := 3) (by decide) (by decide) walshTwo walshTwo_sq
  norm_num at h
  exact h

example : ∑ z : Fin 3 → Fin 2 → Bool,
    pathCharacter (fun _ => 0) z * pathCharacter (fun _ => 1) z = 0 := by
  have hne : (fun _ : Fin 3 => (0 : Fin 2)) ≠ (fun _ => 1) := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrFun h 0)
  rw [sum_pathCharacter_mul, ite_eq_right hne]
