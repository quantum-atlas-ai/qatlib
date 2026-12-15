/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

/-!
# Resource ledgers for fixed-register executions

The interpreter executes native unitary gates, discrete oracle calls, signed Hamiltonian
evolutions, and explicit classical output on a fixed qubit register. Each transition records
the operation it performed. The ledger counts gates and oracle calls from these events,
charges absolute evolution duration, and counts the bits in the actual output stream.

The register remains live throughout a run, including the empty run. Parallel execution uses
independent registers with product inputs and a padded schedule with one instruction per branch
per round. Depth counts rounds, and Hamiltonian time sums exposure across registers.
-/

@[expose] public section

namespace Qatlib.Foundations.ResourceBounds.CostLedger

open Qatlib.Foundations.PureStateMath

/-- Computational basis of a fixed register of `n` qubits. -/
abbrev Basis (n : ℕ) := Fin (2 ^ n)

/-- A fixed-register backend with a discrete oracle, a Hermitian generator, and a native gate set. -/
structure Machine (n : ℕ) where
  oracle : Matrix.unitaryGroup (Basis n) ℂ
  hamiltonian : Matrix (Basis n) (Basis n) ℂ
  hermitian : hamiltonian.IsHermitian
  nativeGates : Set (Matrix.unitaryGroup (Basis n) ℂ)

/-- The instructions available on a backend. Classical output is deterministic emission. -/
inductive Instruction {n : ℕ} (machine : Machine n) where
  | query
  | basic (gate : machine.nativeGates)
  | evolve (time : ℝ)
  | emit (bits : List Bool)

/-- Observations from execution. The macro event marks a source-level invocation. -/
inductive Event where
  | query
  | basic
  | evolve (time : ℝ)
  | emit (bits : List Bool)
  | macro

/-- The observation produced by each primitive transition. -/
def Instruction.event {n : ℕ} {machine : Machine n} : Instruction machine → Event
  | .query => .query
  | .basic _ => .basic
  | .evolve t => .evolve t
  | .emit bits => .emit bits

/-- Apply the quantum part of a primitive instruction to the current state vector. -/
noncomputable def Instruction.advance {n : ℕ} {machine : Machine n}
    (op : Instruction machine) (ψ : QState (Basis n)) : QState (Basis n) :=
  match op with
  | .query => ApplyGate machine.oracle.val ψ
  | .basic g => ApplyGate g.val.val ψ
  | .evolve t => ApplyGate (HamiltonianEvolution machine.hamiltonian t) ψ
  | .emit _ => ψ

/-- The final quantum state and the ordered observations of one execution. -/
structure Execution (n : ℕ) where
  final : QState (Basis n)
  trace : List Event

/-- Execute a word in order and retain the observations of its transitions. -/
noncomputable def execute {n : ℕ} {machine : Machine n} :
    List (Instruction machine) → QState (Basis n) → Execution n
  | [], ψ => ⟨ψ, []⟩
  | op :: rest, ψ =>
    let tail := execute rest (op.advance ψ)
    ⟨tail.final, op.event :: tail.trace⟩

/-- Recover the classical output by concatenating the emitted bit strings in order. -/
def outputBits (trace : List Event) : List Bool :=
  trace.flatMap fun
    | .emit bits => bits
    | _ => []

/-- A primitive word emits one observation per executed instruction. -/
theorem execute_trace {n : ℕ} {machine : Machine n}
    (word : List (Instruction machine)) (ψ : QState (Basis n)) :
    (execute word ψ).trace = word.map Instruction.event := by
  induction word generalizing ψ with
  | nil => rfl
  | cons op rest ih => simp [execute, ih]

/-- Execution preserves Euclidean normalization of the amplitude vector. -/
theorem execute_normalized {n : ℕ} {machine : Machine n}
    (word : List (Instruction machine)) {ψ : QState (Basis n)} (hψ : Normalized ψ) :
    Normalized (execute word ψ).final := by
  induction word generalizing ψ with
  | nil => exact hψ
  | cons op rest ih =>
    apply ih
    cases op with
    | query => exact normalized_applyGate machine.oracle.property hψ
    | basic g => exact normalized_applyGate g.val.property hψ
    | evolve t => exact normalized_applyGate (hamiltonianEvolution_unitary machine.hermitian t) hψ
    | emit _ => exact hψ

/-- Concatenated execution threads the final state into the suffix and appends the observations. -/
theorem execute_append {n : ℕ} {machine : Machine n}
    (a b : List (Instruction machine)) (ψ : QState (Basis n)) :
    execute (a ++ b) ψ =
      let first := execute a ψ
      let second := execute b first.final
      ⟨second.final, first.trace ++ second.trace⟩ := by
  induction a generalizing ψ with
  | nil => rfl
  | cons op rest ih => simp [execute, ih]

/-- Concatenate the given number of copies of a primitive word. -/
def repeatWord {α : Type*} (word : List α) : ℕ → List α
  | 0 => []
  | k + 1 => word ++ repeatWord word k

/-- Align the observations on two independent branches, padding with idle slots. -/
def parallelSchedule : List Event → List Event → List (List Event)
  | [], b => b.map fun e => [e]
  | a, [] => a.map fun e => [e]
  | a :: as, b :: bs => [a, b] :: parallelSchedule as bs

/-- Padding aligns two traces in as many rounds as the longer trace. -/
theorem parallel_schedule_length (a b : List Event) :
    (parallelSchedule a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [parallelSchedule]
  | cons a as ih =>
    cases b with
    | nil => simp [parallelSchedule]
    | cons b bs => simp [parallelSchedule, ih, Nat.succ_max_succ]

/-- A pair of independent executions with separate output registers and bit streams. -/
structure ParallelExecution (n m : ℕ) where
  left : Execution n
  right : Execution m

/-- Run both branches on their own input registers. Their observations determine the schedule. -/
noncomputable def executeParallel {n m : ℕ} {left : Machine n} {right : Machine m}
    (a : List (Instruction left)) (b : List (Instruction right))
    (ψ : QState (Basis n)) (φ : QState (Basis m)) : ParallelExecution n m :=
  ⟨execute a ψ, execute b φ⟩

end Qatlib.Foundations.ResourceBounds.CostLedger
