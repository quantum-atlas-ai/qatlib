/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAOAScaling23.LABSModel.SymmetryAndSuccess
import Mathlib.Tactic.NormNum

/-!
# The length-three random-guess baseline

An optimizer and a strictly worse word witness that the optimum event has
positive mass strictly below one.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QAOAScaling23.LABSModel

/-- The word with only the last bit true is optimal. -/
example : (![false, false, true] : Fin 3 → Bool) ∈ optimalWords 3 := by
  rw [mem_optimal_words_three]
  decide

/-- The all-false word is excluded from the optimal set. -/
example : (fun _ => false) ∉ optimalWords 3 := by
  rw [mem_optimal_words_three]
  simp

/-- The four optimal words give a uniform probability strictly between zero and one. -/
example : 0 < uniformOptimalMass 3 ∧ uniformOptimalMass 3 < 1 := by
  rw [uniform_optimal_mass_three]
  norm_num
