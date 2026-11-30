/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CostModels.CountBridge.ExecutionAccounting

/-!
# Consumer checks for execution-derived resources

A one-qubit run uses a nonidentity oracle, a native bit flip, two nonzero signed evolutions,
and emitted bits. Its certified expansion exercises every public ledger field.
-/

set_option warningAsError true
set_option autoImplicit false

namespace QatlibTests.ExecutionCostLedger

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum (ResourceCost)
open Qatlib.Foundations.ResourceBounds.CostLedger
open Qatlib.Concepts.CostModels.CountBridge
open scoped ENNReal

private def swapBit (i : Basis 1) : Basis 1 :=
  if i = 0 then 1 else 0

/-- Swapping the two computational basis labels twice is the identity. -/
private theorem swap_bit_involutive : Function.Involutive swapBit := by
  intro i
  fin_cases i <;> decide

private noncomputable def flip : Matrix.unitaryGroup (Basis 1) ℂ :=
  ⟨permMatrix swapBit, permMatrix_unitary swap_bit_involutive⟩

private noncomputable def machine : Machine 1 where
  oracle := flip
  hamiltonian := 1
  hermitian := Matrix.isHermitian_one
  nativeGates := {flip}

private noncomputable def nativeFlip : Instruction machine :=
  .basic ⟨flip, rfl⟩

private noncomputable def implementation : List (Instruction machine) :=
  [.evolve 1, .evolve (-1), nativeFlip, .emit [true, false]]

private noncomputable def flipMacro : Macro machine where
  gate := flip
  implementation := implementation
  correct := by
    intro ψ
    change ApplyGate flip.val
      (ApplyGate (HamiltonianEvolution machine.hamiltonian (-1))
        (ApplyGate (HamiltonianEvolution machine.hamiltonian 1) ψ)) = ApplyGate flip.val ψ
    rw [← applyGate_mul (HamiltonianEvolution machine.hamiltonian (-1))
      (HamiltonianEvolution machine.hamiltonian 1), hamiltonianEvolution_neg, applyGate_one]

private noncomputable def source : List (Command machine) :=
  [.primitive .query, .invoke flipMacro]

private noncomputable def input : QState (Basis 1) := Ket 0

/-- A real oracle invocation sends the zero basis state to the other basis state. -/
private theorem query_changes_state :
    (execute ([.query] : List (Instruction machine)) input).final = Ket 1 := by
  change ApplyGate (permMatrix swapBit) (Ket 0) = Ket 1
  exact applyGate_permMatrix_ket swap_bit_involutive 0

/-- The source invocation and the compiled program have identical primitive behavior. -/
example :
    (execute (compileWord source) input).final = (executeSource source input).final ∧
    outputBits (execute (compileWord source) input).trace = [true, false] := by
  have h := congrArg Execution.final (execute_compile source input)
  exact ⟨h, rfl⟩

/-- A nonzero profile is verified against the same run in all four fields. -/
example :
    let run := execute (compileWord [.invoke flipMacro]) input
    let profile := macroStepProfile flipMacro input
    run.final = Ket 1 ∧ profile.basicGates = 1 ∧ profile.space = 1 ∧
      profile.evolve = 2 ∧ profile.classicalBits = 2 := by
  obtain ⟨hFinal, hGates, hSpace, hTime, hBits⟩ := macro_profile_verified flipMacro input
  refine ⟨hFinal.trans (applyGate_permMatrix_ket swap_bit_involutive 0),
    hGates.trans rfl, hSpace.trans rfl, hTime.trans ?_, hBits.trans rfl⟩
  change ENNReal.ofReal |(1 : ℝ)| + (ENNReal.ofReal |(-1 : ℝ)| + (0 + (0 + 0))) = 2
  norm_num

/-- Expansion accounts for one source macro, one query, one native gate, and five rounds. -/
example :
    executionCost (executeSource source input) = (⟨1, 1, 1, 5, 1, 2, 2⟩ : ResourceCost) ∧
    executionCost (execute (compileWord source) input) = (⟨1, 0, 1, 5, 1, 2, 2⟩ : ResourceCost) := by
  have h := execute_compile_cost source input
  suffices hs : executionCost (executeSource source input) = (⟨1, 1, 1, 5, 1, 2, 2⟩ : ResourceCost) by
    exact ⟨hs, h.trans (by rw [hs])⟩
  refine ResourceCost.ext rfl rfl rfl rfl rfl ?_ rfl
  change 0 + (0 + (ENNReal.ofReal |(1 : ℝ)| + (ENNReal.ofReal |(-1 : ℝ)| + (0 + (0 + 0))))) = 2
  norm_num

/-- Sequential append shares the register even when both component words use it. -/
example :
    executionCost (execute (.query :: implementation) input) =
      executionCost (execute (machine := machine) [.query] input) +
        executionCost (execute implementation (Ket 1)) := by
  simpa only [List.singleton_append, query_changes_state] using
    execute_append_cost [.query] implementation input

/-- Three runs reuse the single qubit and execute three oracle invocations. -/
example :
    let run := execute (repeatWord (compileWord source) 3) input
    (executionCost run).queries = 3 ∧ (executionCost run).peakSpace = 1 := by
  dsimp only
  rw [execute_repeat_cost]
  exact ⟨rfl, rfl⟩

/-- Unequal parallel branches occupy two qubits and five rounds, with two oracle calls total. -/
example :
    let run := executeParallel (right := machine) (compileWord source) [.query] input input
    let cost := parallelExecutionCost run
    cost.depth = 5 ∧ cost.peakSpace = 2 ∧ cost.queries = 2 := by
  dsimp only
  rw [execute_parallel_cost]
  exact ⟨rfl, rfl, rfl⟩

#print axioms execute_normalized
#print axioms execute_append_cost
#print axioms execute_repeat_cost
#print axioms execute_parallel_cost
#print axioms compile_repeat
#print axioms execute_source_append_cost
#print axioms execute_compile
#print axioms execute_compile_cost
#print axioms macro_profile_verified

end QatlibTests.ExecutionCostLedger
