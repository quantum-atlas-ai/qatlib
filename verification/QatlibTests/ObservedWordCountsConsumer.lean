/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CostModels.CountBridge.ObservedWordCounts

open Qatlib.Foundations.PureStateMath (QState)
open Qatlib.Concepts.CostModels.CountBridge
open Qatlib.Foundations.ResourceBounds.CostLedger

-- A macro can call the native oracle internally while contributing one source marker.
example {n : ℕ} (machine : Machine n) (ψ : QState (Basis n)) :
    let m : Macro machine := ⟨machine.oracle, [.query], fun _ => rfl⟩
    let cost := executionCost (executeSource [.invoke m] ψ)
    cost.queries = 1 ∧ cost.macroGates = 1 ∧ cost.depth = 1 := by
  dsimp only
  rw [execute_single_macro_step_profile]
  exact ⟨rfl, rfl, rfl⟩
