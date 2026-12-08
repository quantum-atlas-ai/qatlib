/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery.QuarticComparison

/-! # Consumers of the optimal decision-tree and quantum query comparisons -/

set_option autoImplicit false

open Qatlib.Papers.ApproxDegree20.MainResults.Definitions
open Qatlib.Papers.ApproxDegree20.MainResults.OptimalQuery

namespace QatlibTests.OptimalBooleanQuartic

example {n : ℕ} (f : (Fin n → Bool) → Bool) (hq : quantumQueryCost f = 0) :
    detQueryCost f = 0 := by
  have h := deterministic_cost_le_quantum_cost_fourth f
  simp [hq] at h
  exact h

example (f : (Fin 0 → Bool) → Bool) : detQueryCost f = 0 := by
  have h := deterministic_cost_le_degree_mul_block_sensitivity f
  simpa only [exact_degree_empty_input f, Nat.zero_mul, Nat.le_zero] using h

end QatlibTests.OptimalBooleanQuartic
