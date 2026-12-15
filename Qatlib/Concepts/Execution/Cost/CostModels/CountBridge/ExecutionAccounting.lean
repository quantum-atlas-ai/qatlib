/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Cost.ResourceBounds.CostLedger.MacroExpansion
public import Qatlib.Concepts.Circuit.Synthesis.PhaseErrorBound.PhaseErrorSum.ResourceDerivation

/-!
# Fixed-register execution costs

The interpreter in this module's dependency supplies the final state and trace. This module
converts its observations to `Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.ResourceCost`
and verifies all four fields of `Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.StepProfile`.
Sequential execution reuses the register. Parallel execution adds fixed widths and accumulated
work, and uses the padded schedule for depth. Exact macro expansion preserves the full
primitive ledger and removes the source macro count.
-/

@[expose] public section

namespace Qatlib.Concepts.CostModels.CountBridge

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.ResourceBounds.CostLedger
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum (ResourceCost StepProfile repeatCost)
open scoped ENNReal

/-- Charge one observation, with the qubit footprint supplied by the whole execution.
A macro marker occupies no extra scheduled round. -/
noncomputable def eventCharge : Event → ResourceCost
  | .query => ResourceCost.ofOracleStep
  | .basic => ⟨0, 0, 1, 1, 0, 0, 0⟩
  | .evolve t => ⟨0, 0, 0, 1, 0, ENNReal.ofReal |t|, 0⟩
  | .emit bits => ⟨0, 0, 0, 1, 0, 0, bits.length⟩
  | .macro => ⟨0, 1, 0, 0, 0, 0, 0⟩

/-- Aggregate the work in an ordered trace. -/
noncomputable def traceCost (trace : List Event) : ResourceCost :=
  trace.foldr (fun event cost => eventCharge event + cost) 0

/-- Add the actual fixed-register width to the execution's trace account. -/
noncomputable def executionCost {n : ℕ} (result : Execution n) : ResourceCost :=
  { traceCost result.trace with peakSpace := n }

/-- Work tallies compose by sequential addition. -/
theorem trace_cost_append (a b : List Event) :
    traceCost (a ++ b) = traceCost a + traceCost b := by
  induction a with
  | nil => exact (ResourceCost.zero_add _).symm
  | cons e a ih =>
    change eventCharge e + traceCost (a ++ b) = (eventCharge e + traceCost a) + traceCost b
    rw [ih, ResourceCost.add_assoc]

/-- Classical bits charged by the ledger are exactly the length of the output stream. -/
theorem trace_cost_classical_bits (trace : List Event) :
    (traceCost trace).classicalBits = (outputBits trace).length := by
  induction trace with
  | nil => rfl
  | cons e rest ih =>
    change (eventCharge e + traceCost rest).classicalBits = (outputBits (e :: rest)).length
    cases e <;> simp [eventCharge, outputBits, ih]

/-- A sequential primitive run occupies one round per instruction. -/
theorem execute_depth {n : ℕ} {machine : Machine n}
    (word : List (Instruction machine)) (ψ : QState (Basis n)) :
    (executionCost (execute word ψ)).depth = word.length := by
  induction word generalizing ψ with
  | nil => rfl
  | cons op rest ih =>
    change (eventCharge op.event + traceCost (execute rest (op.advance ψ)).trace).depth = _
    have h := ih (op.advance ψ)
    change (traceCost (execute rest (op.advance ψ)).trace).depth = rest.length at h
    cases op <;> simp [Instruction.event, eventCharge, h, Nat.add_comm]

/-- Sequential execution adds work and reuses the same fixed register. -/
theorem execute_append_cost {n : ℕ} {machine : Machine n}
    (a b : List (Instruction machine)) (ψ : QState (Basis n)) :
    executionCost (execute (a ++ b) ψ) =
      executionCost (execute a ψ) + executionCost (execute b (execute a ψ).final) := by
  rw [execute_append]
  ext <;> simp [executionCost, trace_cost_append]

/-- Repeating a word scales its work by the repetition count. The register stays live even
for zero repetitions. -/
theorem execute_repeat_cost {n : ℕ} {machine : Machine n}
    (word : List (Instruction machine)) (ψ : QState (Basis n)) (k : ℕ) :
    executionCost (execute (repeatWord word k) ψ) =
      { repeatCost (executionCost (execute word ψ)) k with peakSpace := n } := by
  induction k generalizing ψ with
  | zero => rfl
  | succ k ih =>
    have fixed : ∀ φ, executionCost (execute word φ) = executionCost (execute word ψ) := by
      intro φ
      simp [executionCost, execute_trace]
    rw [repeatWord, execute_append_cost, ih, fixed (execute word ψ).final,
      Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum.repeatCost_succ]
    ext <;> simp [executionCost]
    all_goals exact add_comm _ _

/-- Sequential source composition adds macro and primitive work and reuses the register. -/
theorem execute_source_append_cost {n : ℕ} {machine : Machine n}
    (a b : List (Command machine)) (ψ : QState (Basis n)) :
    executionCost (executeSource (a ++ b) ψ) =
      executionCost (executeSource a ψ) + executionCost (executeSource b (executeSource a ψ).final) := by
  rw [execute_source_append]
  ext <;> simp [executionCost, trace_cost_append]

/-- A parallel schedule contains all branch work once, regardless of the interleaving. -/
theorem parallel_schedule_work (a b : List Event) :
    traceCost (parallelSchedule a b).flatten = traceCost a + traceCost b := by
  induction a generalizing b with
  | nil => simp [parallelSchedule, ← List.flatMap_def, ResourceCost.zero_add, traceCost]
  | cons a as ih =>
    cases b with
    | nil => simp [parallelSchedule, ← List.flatMap_def, ResourceCost.add_zero, traceCost]
    | cons b bs =>
      change eventCharge a + (eventCharge b + traceCost (parallelSchedule as bs).flatten) =
        (eventCharge a + traceCost as) + (eventCharge b + traceCost bs)
      rw [ih, ← ResourceCost.add_assoc (eventCharge b),
        ResourceCost.add_comm (eventCharge b) (traceCost as),
        ResourceCost.add_assoc (traceCost as), ← ResourceCost.add_assoc (eventCharge a)]

/-- Collect work from the padded schedule and charge the two simultaneously live registers. -/
noncomputable def parallelExecutionCost {n m : ℕ} (result : ParallelExecution n m) :
    ResourceCost :=
  let schedule := parallelSchedule result.left.trace result.right.trace
  { traceCost schedule.flatten with depth := schedule.length, peakSpace := n + m }

/-- Parallel execution adds work and space, and takes the maximum branch depth. -/
theorem execute_parallel_cost {n m : ℕ} {left : Machine n} {right : Machine m}
    (a : List (Instruction left)) (b : List (Instruction right))
    (ψ : QState (Basis n)) (φ : QState (Basis m)) :
    parallelExecutionCost (executeParallel a b ψ φ) =
      { executionCost (execute a ψ) + executionCost (execute b φ) with
        depth := max (executionCost (execute a ψ)).depth (executionCost (execute b φ)).depth
        peakSpace := n + m } := by
  have scheduledDepth :
      (parallelSchedule (execute a ψ).trace (execute b φ).trace).length =
        max (executionCost (execute a ψ)).depth (executionCost (execute b φ)).depth := by
    simp only [parallel_schedule_length, execute_trace, List.length_map, execute_depth]
  ext <;> first
    | exact scheduledDepth
    | simp [executeParallel, parallelExecutionCost, parallel_schedule_work, executionCost]

/-- Erasing macro boundaries leaves every cost field other than the macro count intact. -/
theorem primitive_trace_cost (events : List Event) :
    traceCost (primitiveTrace events) = { traceCost events with macroGates := 0 } := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    have split : traceCost (e :: rest) = eventCharge e + traceCost rest := rfl
    rw [split]
    cases e <;>
      first
      | change traceCost (primitiveTrace rest) = _
        rw [ih]
        ext <;> simp [eventCharge]
      | change _ + traceCost (primitiveTrace rest) = _
        rw [ih]
        ext <;> simp [eventCharge]

/-- Compiled execution retains the full primitive resource budget, charging macro invocations
only at the source level. -/
theorem execute_compile_cost {n : ℕ} {machine : Machine n}
    (word : List (Command machine)) (ψ : QState (Basis n)) :
    executionCost (execute (compileWord word) ψ) =
      { executionCost (executeSource word ψ) with macroGates := 0 } := by
  rw [execute_compile]
  simp only [executionCost, primitive_trace_cost]

/-- A public step profile read from the execution of a macro implementation. -/
noncomputable def macroStepProfile {n : ℕ} {machine : Machine n} (m : Macro machine)
    (ψ : QState (Basis n)) : StepProfile :=
  let run := execute m.implementation ψ
  let cost := executionCost run
  ⟨cost.basicGates, cost.peakSpace, cost.hamiltonianTime, (outputBits run.trace).length⟩

/-- All four profile fields agree with the same compiled execution, and its quantum
output agrees with the declared macro. This also certifies each nonzero field. -/
theorem macro_profile_verified {n : ℕ} {machine : Machine n} (m : Macro machine)
    (ψ : QState (Basis n)) :
    let run := execute (compileWord [.invoke m]) ψ
    let p := macroStepProfile m ψ
    let cost := executionCost run
    run.final = ApplyGate m.gate.val ψ ∧
      p.basicGates = cost.basicGates ∧ p.space = cost.peakSpace ∧
      p.evolve = cost.hamiltonianTime ∧ p.classicalBits = cost.classicalBits := by
  simp only [compileWord, List.append_nil]
  exact ⟨m.correct ψ, rfl, rfl, rfl, (trace_cost_classical_bits _).symm⟩

end Qatlib.Concepts.CostModels.CountBridge
