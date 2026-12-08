/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdversarySrch07.AdversarySdp.DualBounds

/-! # An attainable ordered-search optimum and the endpoint of the odd construction -/

open Qatlib.Papers.AdversarySrch07.MainResults.OptimalBound
open Qatlib.Papers.AdversarySrch07.AdversarySdp

-- At size one the printed odd weights are feasible and strictly below the maximum.
example : IsGreatest (primalValues 1) 1 ∧ IsLeast (dualValues 1) 1 ∧
    objective 1 (gammaOdd 0) < 1 := by
  have opt := optimal_value_odd 0
  simp only [Nat.mul_zero, Nat.zero_add, singleton_odd_value_formula] at opt
  exact ⟨opt.1, opt.2, gammaOdd_zero_primal.2.2.trans_lt (by norm_num)⟩
