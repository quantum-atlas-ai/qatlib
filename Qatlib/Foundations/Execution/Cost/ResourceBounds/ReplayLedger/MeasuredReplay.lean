/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Cost.ResourceBounds.CostLedger.MacroExpansion
public import Qatlib.Foundations.Execution.Cost.ResourceBounds.ReplayLedger.RetryBudget
public import Qatlib.Foundations.Information.Instruments.InstrumentCore.Measurement.Basic
import Mathlib.Tactic.Linarith

/-!
# Measured replay on a fixed register

A source program runs on a prepared input state and measures whether its basis index lies in
a designated acceptance set. Success returns the conditional state. Failure runs a recovery
program on the complementary conditional state and explicitly reloads the prepared input.
The measurement and reload appear in the same event trace as the executed source commands.
Reloading establishes the common input required for the geometric replay law.

The prices are additive logical charges. The implementation of a physical reload, the
hardware schedule, and any synthesis overhead belong to the chosen backend.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.ResourceBounds.ReplayLedger

open CostLedger
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.Measurement

variable {n : ℕ} {machine : Machine n}

/-- Events from the source interpreter, a binary measurement, or preparation of a fresh input. -/
inductive ReplayEvent where
  | operation (event : CostLedger.Event)
  | measured (accepted : Bool)
  | reload

/-- Additive charges for source events, binary measurement, and input reload. -/
structure ReplayPrices where
  /-- The price of each observation from the source interpreter. -/
  operation : CostLedger.Event → ℝ
  /-- The measurement charge, common to the two outcomes. -/
  measurement : ℝ
  /-- The charge for preparing a fresh copy of the specified input. -/
  reload : ℝ

/-- Price a replay event using its actual kind. -/
def ReplayPrices.price (prices : ReplayPrices) : ReplayEvent → ℝ
  | .operation event => prices.operation event
  | .measured _ => prices.measurement
  | .reload => prices.reload

/-- A measured attempt and the recovery program to run on failure. -/
structure ReplayPlan (machine : Machine n) where
  /-- The word executed on each prepared input before the binary measurement. -/
  attempt : List (Command machine)
  /-- The basis indices constituting success. -/
  accept : Finset (Basis n)
  /-- The word executed only on the failure branch, before reloading the input. -/
  recovery : List (Command machine)

/-- The mass, returned state, and event trace of a selected measurement history. -/
structure ReplayExecution (n : ℕ) where
  /-- The joint Born mass of the observed outcomes. -/
  mass : ℝ
  /-- The conditional state on success, or a fresh input on failure. -/
  next : QState (Basis n)
  /-- The source, measurement, and reload events that occur on the branch. -/
  events : List ReplayEvent

/-- Execute the branch of a measured attempt. Its returned state is normalized on every
positive-mass outcome from a normalized input. -/
noncomputable def runBranch (plan : ReplayPlan machine) (ψ : QState (Basis n))
    (accepted : Bool) : ReplayExecution n :=
  let before := executeSource plan.attempt ψ
  let selected := if accepted then plan.accept else plan.acceptᶜ
  let probability := MeasureProb before.final selected
  let post := PostMeasure before.final selected
  let observations := before.trace.map ReplayEvent.operation ++ [ReplayEvent.measured accepted]
  if accepted then ⟨probability, post, observations⟩
  else
    let recovery := executeSource plan.recovery post
    ⟨probability, ψ, observations ++ recovery.trace.map ReplayEvent.operation ++ [.reload]⟩

/-- Success probability is read from the accepted branch of the actual attempt. -/
noncomputable def successProbability (plan : ReplayPlan machine) (ψ : QState (Basis n)) : ℝ :=
  (runBranch plan ψ true).mass

/-- The event trace of the indicated outcome, including the actual source executions. -/
noncomputable def attemptEvents (plan : ReplayPlan machine) (ψ : QState (Basis n))
    (accepted : Bool) : List ReplayEvent :=
  (runBranch plan ψ accepted).events

/-- The source word preserves normalization by exact compilation to primitive execution. -/
private theorem executeSource_normalized (word : List (Command machine)) {ψ : QState (Basis n)}
    (hψ : Normalized ψ) : Normalized (executeSource word ψ).final := by
  have h := congrArg Execution.final (execute_compile word ψ)
  exact h ▸ execute_normalized (compileWord word) hψ

/-- Success returns the conditional state on the accepted indices. -/
theorem runBranch_success_next (plan : ReplayPlan machine) (ψ : QState (Basis n)) :
    (runBranch plan ψ true).next = PostMeasure (executeSource plan.attempt ψ).final plan.accept :=
  rfl

/-- After failure the next attempt starts from precisely the same prepared input. -/
@[simp] theorem runBranch_failure_next (plan : ReplayPlan machine) (ψ : QState (Basis n)) :
    (runBranch plan ψ false).next = ψ := rfl

/-- Every positive-mass branch of a normalized input returns a normalized state. -/
theorem runBranch_normalized (plan : ReplayPlan machine) {ψ : QState (Basis n)}
    (hψ : Normalized ψ) (accepted : Bool) (hmass : 0 < (runBranch plan ψ accepted).mass) :
    Normalized (runBranch plan ψ accepted).next := by
  cases accepted with
  | false => exact hψ
  | true => exact normalized_postMeasure hmass

/-- The unsuccessful Born mass is the complement of the successful Born mass. -/
theorem runBranch_failure_mass (plan : ReplayPlan machine) {ψ : QState (Basis n)}
    (hψ : Normalized ψ) : (runBranch plan ψ false).mass = 1 - successProbability plan ψ := by
  let φ := (executeSource plan.attempt ψ).final
  change MeasureProb φ plan.acceptᶜ = 1 - MeasureProb φ plan.accept
  have htotal : MeasureProb φ Finset.univ = 1 :=
    measureProb_univ (executeSource_normalized plan.attempt hψ)
  have hparts : MeasureProb φ plan.accept + MeasureProb φ plan.acceptᶜ =
      MeasureProb φ Finset.univ := Finset.sum_add_sum_compl plan.accept (BornProb φ)
  linarith

/-- The accepted branch of a normalized input has probability between zero and one. -/
theorem successProbability_bounds (plan : ReplayPlan machine) {ψ : QState (Basis n)}
    (hψ : Normalized ψ) : 0 ≤ successProbability plan ψ ∧ successProbability plan ψ ≤ 1 := by
  refine ⟨measureProb_nonneg _ _, ?_⟩
  have h : 0 ≤ (runBranch plan ψ false).mass := measureProb_nonneg _ _
  rw [runBranch_failure_mass plan hψ] at h
  linarith

/-- The successful trace consists of source events followed by a successful measurement. -/
theorem attemptEvents_success (plan : ReplayPlan machine) (ψ : QState (Basis n)) :
    attemptEvents plan ψ true =
      (executeSource plan.attempt ψ).trace.map ReplayEvent.operation ++ [.measured true] := rfl

/-- The failure trace records the complementary measurement, recovery at its conditional
input, and the reload, including on the last failed attempt of a capped replay. -/
theorem attemptEvents_failure (plan : ReplayPlan machine) (ψ : QState (Basis n)) :
    attemptEvents plan ψ false =
      (executeSource plan.attempt ψ).trace.map ReplayEvent.operation ++ [.measured false] ++
      (executeSource plan.recovery
        (PostMeasure (executeSource plan.attempt ψ).final plan.acceptᶜ)).trace.map
          ReplayEvent.operation ++ [.reload] := by
  simp only [attemptEvents, runBranch, Bool.false_eq_true, ite_false, List.append_assoc]

/-- Execute the selected finite history, stopping at success. A history containing another
outcome after success is invalid. The empty history returns unit mass and an empty trace. -/
noncomputable def runReplayHistory (plan : ReplayPlan machine) :
    List Bool → QState (Basis n) → Option (ReplayExecution n)
  | [], ψ => some ⟨1, ψ, []⟩
  | [true], ψ => some (runBranch plan ψ true)
  | true :: _ :: _, _ => none
  | false :: rest, ψ =>
    let failure := runBranch plan ψ false
    (runReplayHistory plan rest failure.next).map fun suffix =>
      ⟨failure.mass * suffix.mass, suffix.next, failure.events ++ suffix.events⟩

/-- Prefixing failures multiplies the remaining mass by their exact geometric factor and
prefixes one full failure trace per attempt. -/
theorem runReplayHistory_prefix_failures (plan : ReplayPlan machine) {ψ : QState (Basis n)}
    (hψ : Normalized ψ) (k : ℕ) (rest : List Bool) :
    runReplayHistory plan (List.replicate k false ++ rest) ψ =
      (runReplayHistory plan rest ψ).map (fun r =>
        ⟨(1 - successProbability plan ψ) ^ k * r.mass, r.next,
          repeatWord (attemptEvents plan ψ false) k ++ r.events⟩) := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, pow_zero, one_mul, repeatWord]
    cases runReplayHistory plan rest ψ <;> rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, runReplayHistory,
      runBranch_failure_next, runBranch_failure_mass plan hψ, ih]
    cases runReplayHistory plan rest ψ with
    | none => rfl
    | some r =>
      simp only [Option.map_some, repeatWord, pow_succ', mul_assoc, List.append_assoc, attemptEvents]

/-- The two forms of terminal histories allowed at the attempt cap. -/
def terminalOutcomes (cap : ℕ) : Option (Fin cap) → List Bool
  | none => List.replicate cap false
  | some i => List.replicate i.val false ++ [true]

/-- A terminal history's mass and events, produced by the same measurement execution, agree
with the geometric distribution and the capped trace used by the budget theorems. -/
theorem runReplayHistory_terminal (plan : ReplayPlan machine) {ψ : QState (Basis n)}
    (hψ : Normalized ψ) (cap : ℕ) (outcome : Option (Fin cap)) :
    ∃ r, runReplayHistory plan (terminalOutcomes cap outcome) ψ = some r ∧
      r.mass = terminalMass (successProbability plan ψ) cap outcome ∧
      r.events = terminalTrace (attemptEvents plan ψ) cap outcome := by
  cases outcome with
  | none =>
    rw [terminalOutcomes, ← List.append_nil (List.replicate cap false),
      runReplayHistory_prefix_failures plan hψ]
    simp [runReplayHistory, terminalMass, terminalTrace]
  | some i =>
    rw [terminalOutcomes, runReplayHistory_prefix_failures plan hψ]
    simp only [runReplayHistory, Option.map_some, Option.some.injEq, terminalMass, firstSuccessMass,
      terminalTrace, successProbability, attemptEvents]
    exact ⟨_, rfl, rfl, rfl⟩

/-- A failure costs at least as much as a success when all event prices are nonnegative.
The two measurement outcomes carry the same charge. -/
theorem attempt_success_cost_le_failure (plan : ReplayPlan machine) (ψ : QState (Basis n))
    (prices : ReplayPrices) (hprice : ∀ e, 0 ≤ prices.price e) :
    eventCost prices.price (attemptEvents plan ψ true) ≤
      eventCost prices.price (attemptEvents plan ψ false) := by
  rw [attemptEvents_success, attemptEvents_failure]
  simp only [eventCost_append]
  have hreload := hprice ReplayEvent.reload
  have hrecovery := eventCost_nonneg prices.price hprice
    ((executeSource plan.recovery
      (PostMeasure (executeSource plan.attempt ψ).final plan.acceptᶜ)).trace.map ReplayEvent.operation)
  simp only [eventCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    ReplayPrices.price] at hreload hrecovery ⊢
  linarith

/-- The measured plan has a sharp capped budget over its positive-Born-mass histories. -/
theorem measured_truncated_budget (plan : ReplayPlan machine) {ψ : QState (Basis n)}
    (hψ : Normalized ψ) (prices : ReplayPrices) (hprice : ∀ e, 0 ≤ prices.price e) (cap : ℕ) :
    ∃ outcome, 0 < terminalMass (successProbability plan ψ) cap outcome ∧
      eventCost prices.price (terminalTrace (attemptEvents plan ψ) cap outcome) =
        truncatedWorstBudget prices.price (attemptEvents plan ψ) (successProbability plan ψ) cap ∧
      ∀ other, 0 < terminalMass (successProbability plan ψ) cap other →
        eventCost prices.price (terminalTrace (attemptEvents plan ψ) cap other) ≤
          truncatedWorstBudget prices.price (attemptEvents plan ψ) (successProbability plan ψ) cap :=
  truncatedWorstBudget_exact prices.price (attemptEvents plan ψ)
    (successProbability_bounds plan hψ).2 cap (eventCost_nonneg prices.price hprice _)
    (attempt_success_cost_le_failure plan ψ prices hprice)

end Qatlib.Foundations.ResourceBounds.ReplayLedger
