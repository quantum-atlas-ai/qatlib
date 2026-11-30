/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantWalkSpec04.MainResults.JohnsonRelationSearch

set_option warningAsError true

open Qatlib.Papers.QuantWalkSpec04.MainResults
open Qatlib.Papers.QuantWalkSpec04.MainResults.Applications

example :
    ∃ M : RelationSearchMachine (Fin 4) (Fin 4),
      M.queryBudget ≤ 4004 ∧
      (∀ f, relationHitProb (· < ·) f 2 = 0 → M.acceptProbability f = 0) ∧
      (∀ f, (1 / 2 : ℝ) ≤ relationHitProb (· < ·) f 2 →
        (1 / 1000 : ℝ) ≤ M.acceptProbability f) := by
  obtain ⟨M, hcost, hzero, hhit⟩ :=
    relationSearch_on_johnson_chain (N := 4) (k := 2) (Y := Fin 4) (· < ·)
      (by decide) (by decide) (1 / 2) (by norm_num)
  have hs : Real.sqrt (((2 : ℕ) : ℝ) / (1 / 2)) = 2 := by
    rw [show ((2 : ℕ) : ℝ) / (1 / 2) = (2 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs] at hcost
  norm_num at hcost
  exact ⟨M, hcost, hzero, hhit⟩
