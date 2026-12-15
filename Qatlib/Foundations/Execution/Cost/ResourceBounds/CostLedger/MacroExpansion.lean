/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Execution.Cost.ResourceBounds.CostLedger.ExecutionTrace

/-!
# Certified macro expansion and execution profiles

A macro declares a unitary action and carries a primitive implementation whose quantum output
agrees on every input vector. Classical outputs and resource charges come from running that
implementation. Compilation expands each macro and preserves the final vector and ordered
primitive transcript. The source adds a macro invocation marker that affects only the macro
count. This is exact compilation for the chosen backend, with no approximation parameter.
-/

@[expose] public section

namespace Qatlib.Foundations.ResourceBounds.CostLedger

open Qatlib.Foundations.PureStateMath

/-- A unitary macro with a certified implementation on the chosen machine. -/
structure Macro {n : ℕ} (machine : Machine n) where
  gate : Matrix.unitaryGroup (Basis n) ℂ
  implementation : List (Instruction machine)
  correct : ∀ ψ, (execute implementation ψ).final = ApplyGate gate.val ψ

/-- A source command is a primitive instruction or a certified macro invocation. -/
inductive Command {n : ℕ} (machine : Machine n) where
  | primitive (op : Instruction machine)
  | invoke (macroOp : Macro machine)

/-- Expand every source macro to its actual primitive implementation in program order. -/
def compileWord {n : ℕ} {machine : Machine n} :
    List (Command machine) → List (Instruction machine)
  | [] => []
  | .primitive op :: rest => op :: compileWord rest
  | .invoke m :: rest => m.implementation ++ compileWord rest

/-- Expansion commutes with source concatenation in execution order. -/
theorem compile_append {n : ℕ} {machine : Machine n} (a b : List (Command machine)) :
    compileWord (a ++ b) = compileWord a ++ compileWord b := by
  induction a with
  | nil => rfl
  | cons cmd rest ih => cases cmd <;> simp [compileWord, ih, List.append_assoc]

/-- Expansion commutes with repeating a source word. -/
theorem compile_repeat {n : ℕ} {machine : Machine n} (word : List (Command machine)) (k : ℕ) :
    compileWord (repeatWord word k) = repeatWord (compileWord word) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatWord, compile_append, ih]

/-- Interpret primitive commands directly. A macro applies its declared action and records
the observations from its implementation at the invocation input. -/
noncomputable def executeSource {n : ℕ} {machine : Machine n} :
    List (Command machine) → QState (Basis n) → Execution n
  | [], ψ => ⟨ψ, []⟩
  | .primitive op :: rest, ψ =>
    let tail := executeSource rest (op.advance ψ)
    ⟨tail.final, op.event :: tail.trace⟩
  | .invoke m :: rest, ψ =>
    let tail := executeSource rest (ApplyGate m.gate.val ψ)
    ⟨tail.final, .macro :: (execute m.implementation ψ).trace ++ tail.trace⟩

/-- Concatenated source execution threads the state and appends the full traces. -/
theorem execute_source_append {n : ℕ} {machine : Machine n}
    (a b : List (Command machine)) (ψ : QState (Basis n)) :
    executeSource (a ++ b) ψ =
      let first := executeSource a ψ
      let second := executeSource b first.final
      ⟨second.final, first.trace ++ second.trace⟩ := by
  induction a generalizing ψ with
  | nil => rfl
  | cons cmd rest ih => cases cmd <;> simp [executeSource, ih, List.append_assoc]

/-- Remove source-level macro boundaries from an execution trace. -/
def primitiveTrace (events : List Event) : List Event :=
  events.filter fun
    | .macro => false
    | _ => true

/-- A native observation survives macro erasure. -/
@[simp] theorem primitive_trace_event_cons {n : ℕ} {machine : Machine n}
    (op : Instruction machine) (rest : List Event) :
    primitiveTrace (op.event :: rest) = op.event :: primitiveTrace rest := by
  cases op <;> rfl

/-- A macro boundary contributes no primitive event. -/
@[simp] theorem primitive_trace_macro_cons (rest : List Event) :
    primitiveTrace (.macro :: rest) = primitiveTrace rest := rfl

/-- Macro erasure preserves concatenation order. -/
theorem primitive_trace_append (a b : List Event) :
    primitiveTrace (a ++ b) = primitiveTrace a ++ primitiveTrace b :=
  List.filter_append a b

/-- Primitive execution is unaffected by erasure of macro boundaries. -/
theorem primitive_trace_execute {n : ℕ} {machine : Machine n}
    (word : List (Instruction machine)) (ψ : QState (Basis n)) :
    primitiveTrace (execute word ψ).trace = (execute word ψ).trace := by
  induction word generalizing ψ with
  | nil => rfl
  | cons op rest ih => simp [execute, ih]

/-- Exact macro compilation preserves the final state and every primitive event in order. -/
theorem execute_compile {n : ℕ} {machine : Machine n}
    (word : List (Command machine)) (ψ : QState (Basis n)) :
    execute (compileWord word) ψ =
      let source := executeSource word ψ
      ⟨source.final, primitiveTrace source.trace⟩ := by
  induction word generalizing ψ with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd with
    | primitive op => simp [compileWord, execute, executeSource, ih]
    | invoke m =>
      simp [compileWord, execute_append, m.correct, ih, executeSource,
        primitive_trace_append, primitive_trace_execute]

end Qatlib.Foundations.ResourceBounds.CostLedger
