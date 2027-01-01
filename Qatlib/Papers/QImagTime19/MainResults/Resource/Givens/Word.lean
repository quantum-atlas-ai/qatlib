/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Instruction

@[expose] public section

/-!
# A native list for the specified sequence of two-level instructions

Compile each instruction in execution order. Numerical work counts
only the choices of single-qubit matrices. List and address handling
are outside this real-arithmetic model. The number of emitted gates
bounds the physical operations separately.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CircuitImpl.MultiControl

open Synthesis

variable {m q : ℕ}

/-- Join the separately computed parameter tables in the original
instruction order, adding their numerical costs. -/
def emit : List (TwoLevelInstruction (Reg (m+1))) →
    DenseElimination.Run (List (ReflectionGate (m+1)))
  | [] => ⟨[],0⟩
  | g :: ts => (instruction g).bind fun gs =>
    (emit ts).bind fun ps => ⟨gs ++ ps,0⟩

/-- The work and gate bounds use the given number of instructions,
without assuming a complete decomposition of a dense matrix. -/
theorem emit_spec (ts : List (TwoLevelInstruction (Reg (m+1))))
    (h : ∀ g ∈ ts, twoLevelLegal g) :
    let r := emit ts
    Implements (twoLevelProgram ts) r.value ∧
      r.value.length ≤ perInstruction (m+1) * ts.length ∧ r.work ≤ 529*m * ts.length := by
  induction ts with
  | nil => simp [emit, Implements, reflectionLegal, reflectionProgramMatrix, twoLevelProgram]
  | cons g ts ih =>
    obtain ⟨hg,ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨⟨hl,he⟩,hn,hw⟩ := instruction_spec g hg
    obtain ⟨⟨hl',he'⟩,hn',hw'⟩ := ih ht
    dsimp only [emit, DenseElimination.Run.bind, List.length_cons]
    refine ⟨⟨reflectionLegal_append _ _ |>.mpr ⟨hl,hl'⟩, ?_⟩, ?_, ?_⟩
    · rw [reflectionProgramMatrix_append, he, he', twoLevelProgram_cons]
    · rw [List.length_append, Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add hn' hn
    · rw [Nat.mul_succ]
      omega

/-- Compilation for a register with a supplied proof of positive
width. A scalar system has separate physical semantics. -/
def nativeWord (hq : 0 < q) : List (TwoLevelInstruction (Reg q)) →
    DenseElimination.Run (List (ReflectionGate q)) :=
  match q, hq with
  | m+1, _ => emit (m := m)

theorem nativeWord_spec (hq : 0 < q) (ts : List (TwoLevelInstruction (Reg q)))
    (h : ∀ g ∈ ts, twoLevelLegal g) :
    let r := nativeWord hq ts
    Implements (twoLevelProgram ts) r.value ∧
      r.value.length ≤ perInstruction q * ts.length ∧ r.work ≤ 529*(q-1) * ts.length := by
  cases q with
  | zero => omega
  | succ k => exact emit_spec ts h

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
