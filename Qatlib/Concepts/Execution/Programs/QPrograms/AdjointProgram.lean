/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.ProgramKit
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.AdjointInstructions
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords

@[expose] public section

/-!
# Bind a bidirectional oracle word to a readout program

`CoherentOAA.evaluate` takes a matrix product in written order. The first
instruction in a `Program` acts first, so binding reverses the list. The
result has no open calls. Count the original slots before substituting the
oracle, even if the supplied matrix happens to equal a fixed gate.
-/

noncomputable section

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CircuitLang.QueryWords
open Matrix

namespace Qatlib.Concepts.ProgramKit

/-- A product of fixed gates and forward or adjoint oracle slots with a final readout. -/
structure AdjointProgram (I O : Type*) [Fintype I] [DecidableEq I] where
  word : List (AdjointStep I)
  unitary : ∀ V, AdjointStep.gate V ∈ word → V ∈ Matrix.unitaryGroup I ℂ
  decode : I → O

namespace AdjointProgram

variable {I O : Type*} [Fintype I] [DecidableEq I] (p : AdjointProgram I O)

/-- Count all forward and inverse calls before binding. -/
def queries : ℕ := adjointQueryCount p.word

/-- Count only the fixed gates before binding. -/
def gates : ℕ := adjointGateCount p.word

/-- Substitute the oracle and reverse matrix product order to get execution order. -/
def bind (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) : Program I O where
  word := (p.word.map fun s => Step.gate (instructionMatrix U s)).reverse
  unitary := by
    intro V hV
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp (List.mem_reverse.mp hV)
    cases s with
    | gate W => cases eq; exact p.unitary W hs
    | forward => cases eq; exact hU
    | backward => cases eq; exact conjTranspose_mem_unitaryGroup hU
  decode := p.decode

/-- Binding accounts for each query and fixed gate exactly once. -/
theorem size_bind (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    (p.bind U hU).size = p.queries + p.gates := by
  simp only [bind, Program.size, Size, List.length_reverse, List.length_map, queries, gates]
  induction p.word with
  | nil => rfl
  | cons s w ih => cases s <;> simp [adjointQueryCount, adjointGateCount, ih] <;> omega

/-- Binding leaves no further oracle dependence. -/
theorem queries_bind (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    (p.bind U hU).queries = 0 := by
  simp only [Program.queries, bind]
  induction p.word with
  | nil => rfl
  | cons s w ih => simp [queryCount_append, ih]

/-- The executed matrix, including the order and direction of every oracle call. -/
theorem denote_bind (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    Denote 1 (p.bind U hU).word = evaluate U p.word := by
  simp only [bind]
  induction p.word with
  | nil => exact denote_nil _
  | cons s w ih =>
    simp only [List.map_cons, List.reverse_cons, denote_append, denote_gate, denote_nil,
      one_mul, ih, evaluate]

/-- State-level compatibility with matrix evaluation. -/
theorem run_bind (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (ψ : QState I) :
    (p.bind U hU).run 1 ψ = ApplyGate (evaluate U p.word) ψ := by
  rw [Program.run, run_denote, p.denote_bind U hU]

end AdjointProgram

end Qatlib.Concepts.ProgramKit
