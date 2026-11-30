/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ECDLPResource17.GateDepth.WireReadiness
import Mathlib.Data.Fintype.Basic

open Qatlib.Papers.ECDLPResource17.GateDepth

namespace QatlibTests.ECDLPWireReadiness

private def word : List (Gate (Fin 6)) :=
  [⟨{0, 1, 2}, true⟩, ⟨{2, 3}, false⟩, ⟨{3, 4, 5}, true⟩]

/-- The two disjoint Toffoli supports cannot run in the same layer because the intervening
zero-duration gate passes readiness from wire 2 to wire 3. -/
theorem bridge_requires_two_layers {final : Fin 6 → ℕ}
    (schedule : Feasible word (fun _ => 0) final) : 2 ≤ Finset.univ.sup final := by
  have depth : toffoliDepth word = 2 := by decide
  rw [← depth]
  exact (toffoli_depth_optimal word).2 schedule

end QatlibTests.ECDLPWireReadiness
