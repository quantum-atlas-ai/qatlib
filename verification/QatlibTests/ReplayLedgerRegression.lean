/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.ResourceBounds.ReplayLedger.MeasuredReplay
import Qatlib.Foundations.ResourceBounds.ReplayLedger.FrozenReplay
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.ResourceBounds CostLedger ReplayLedger
open Qatlib.Foundations.PureStateMath

private def emittedAttempt {n : ℕ} {machine : Machine n} (accept : Finset (Basis n)) :
    ReplayPlan machine :=
  ⟨[.primitive (.emit [true])], accept, [.primitive (.emit [false])]⟩

example {n : ℕ} {machine : Machine n} (accept : Finset (Basis n)) (ψ : QState (Basis n)) :
    attemptEvents (emittedAttempt (machine := machine) accept) ψ false =
      [.operation (.emit [true]), .measured false, .operation (.emit [false]), .reload] := rfl

example {n : ℕ} {machine : Machine n} (accept : Finset (Basis n)) (ψ : QState (Basis n))
    (hψ : Normalized ψ) :
    let plan := emittedAttempt (machine := machine) accept
    (runBranch plan ψ false).mass = 1 - successProbability plan ψ ∧
      (runBranch plan ψ false).next = ψ :=
  ⟨runBranch_failure_mass _ hψ, runBranch_failure_next _ _⟩

example {n : ℕ} {machine : Machine n} (plan : ReplayPlan machine) (ψ : QState (Basis n)) :
    runReplayHistory plan [true, false] ψ = none := rfl

example {n : ℕ} {machine : Machine n} (plan : ReplayPlan machine) (ψ : QState (Basis n))
    (hψ : Normalized ψ) :
    ∃ r, runReplayHistory plan [false, false] ψ = some r ∧
      r.mass = (1 - successProbability plan ψ) ^ 2 ∧
      r.events = attemptEvents plan ψ false ++ attemptEvents plan ψ false := by
  have h := runReplayHistory_terminal plan hψ 2 none
  simpa [terminalOutcomes, terminalMass, terminalTrace, repeatWord] using h

private def testAttempts : Bool → List Unit
  | true => [()]
  | false => [(), ()]

example : truncatedExpectation (fun _ => 1) testAttempts (1 / 4) 2 = 49 / 16 := by
  rw [truncatedExpectation_eq]
  norm_num [testAttempts, eventCost, Finset.sum_range_succ]

example : truncatedWorstBudget (fun _ => 1) testAttempts 0 3 = 6 := by
  norm_num [truncatedWorstBudget, testAttempts, eventCost]

example : truncatedWorstBudget (fun _ => 1) testAttempts 1 3 = 1 := by
  norm_num [truncatedWorstBudget, testAttempts, eventCost]

example (p : ℝ) : truncatedWorstBudget (fun _ => 1) testAttempts p 0 = 0 := by
  simp [truncatedWorstBudget]

example {n : ℕ} {machine : Machine n} (price : CostLedger.Event → ℝ)
    (a b : InverseWords machine) (first second : ℕ → InverseWords machine)
    (ψ : QState (Basis n)) :
    inversePairCharge price (replayStages a first second 2) ψ -
        inversePairCharge price (replayStages b first second 2) ψ =
      9 * (inversePairCharge price a ψ - inversePairCharge price b ψ) := by
  have h := inversePairCharge_replayStages_sub price a b first second ψ 2
  norm_num at h
  exact h
