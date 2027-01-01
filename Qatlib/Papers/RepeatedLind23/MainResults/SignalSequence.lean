/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.ControlledWalk

@[expose] public section

/-!
# Compiling the rotation sequence and the inverse walk powers

Only forward and backward block queries, single-bit rotations and fixed
reflections or flips occur. No amplitude amplification word is used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Direct

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open Polynomial

/-- Compile a polynomial sequence using one corrected controlled shift per degree. -/
def synth (F : Matrix H I ℂ) :
    {d : ℕ} → {p q : ℂ[X]} → Sequence d p q → List (AdjointStep (Host H))
  | _, _, _, .base r => [.gate (turnGate (Payload H) r)]
  | _, _, _, .next r s => .gate (turnGate (Payload H) r) :: (shift F ++ synth F s)

/-- Undo one power of the walk on the first branch by exchanging the two controls. -/
def retreat (F : Matrix H I ℂ) : List (AdjointStep (Host H)) :=
  .gate (swapBit (Payload H)) :: (adjointCircuit (shift F) ++ [.gate (swapBit (Payload H))])

/-- Remove the displacement of a polynomial obtained by clearing negative powers. -/
def rewind (F : Matrix H I ℂ) : ℕ → List (AdjointStep (Host H))
  | 0 => []
  | n+1 => retreat F ++ rewind F n

variable {d : ℕ} {p q : ℂ[X]}

omit [DecidableEq I] in
/-- The rotation sequence has two block queries per degree and one more rotation than shifts. -/
theorem synth_counts (F : Matrix H I ℂ) (s : Sequence d p q) :
    adjointQueryCount (synth F s) = 2*d ∧ adjointGateCount (synth F s) = 3*d + 1 := by
  induction s with
  | base r => exact ⟨rfl,rfl⟩
  | next r s ih =>
    simp only [synth,adjointQueryCount,adjointGateCount,adjointQueryCount_append,
      adjointGateCount_append,(shift_count F).1,(shift_count F).2,ih.1,ih.2]
    omega

omit [DecidableEq I] in
/-- One degree of the compensating shift costs two block queries and four fixed gates. -/
theorem rewind_counts (F : Matrix H I ℂ) (n : ℕ) :
    adjointQueryCount (rewind F n) = 2*n ∧ adjointGateCount (rewind F n) = 4*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [rewind,retreat,adjointQueryCount,adjointGateCount,adjointQueryCount_append,
      adjointGateCount_append,adjointQueryCount_adjointCircuit,adjointGateCount_adjointCircuit,
      (shift_count F).1,(shift_count F).2,ih.1,ih.2]
    omega

/-- Every explicit gate in the rotation sequence is unitary. -/
theorem synth_legal {F : Matrix H I ℂ} (hf : IsIsometry F) (s : Sequence d p q) :
    WellFormedAdjointCircuit (synth F s) := by
  induction s with
  | base r => simp only [synth,WellFormedAdjointCircuit.gate_cons_iff,turn_unitary,
      WellFormedAdjointCircuit.nil,and_self]
  | next r s ih =>
    rw [synth,WellFormedAdjointCircuit.gate_cons_iff]
    exact ⟨turn_unitary _,(shift_legal hf).append ih⟩

/-- Every explicit gate in the inverse powers is unitary. -/
theorem rewind_legal {F : Matrix H I ℂ} (hf : IsIsometry F) (n : ℕ) :
    WellFormedAdjointCircuit (rewind F n) := by
  induction n with
  | zero => simp [rewind]
  | succ n ih =>
    apply WellFormedAdjointCircuit.append _ ih
    rw [retreat,WellFormedAdjointCircuit.gate_cons_iff]
    exact ⟨swap_unitary,(shift_legal hf).adjointCircuit.append (by simp [swap_unitary])⟩

omit [DecidableEq I] in
/-- Evaluating the compiled word realizes the polynomial sequence on the lifted walk. -/
theorem synth_eval {U : Matrix H H ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (F : Matrix H I ℂ) (s : Sequence d p q) :
    evaluate (oracle U) (synth F s) = response (lifted U F) s := by
  induction s with
  | base r => simp [synth,evaluate,instructionMatrix,response]
  | next r s ih =>
    rw [synth,evaluate,instructionMatrix,evaluate_append,shift_eval hu,ih,response,
      Matrix.mul_assoc]

omit [DecidableEq I] in
/-- Evaluation of the rewind word on an arbitrary pair of matrix columns. -/
theorem rewind_action {U : Matrix H H ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (F : Matrix H I ℂ) (n : ℕ) {K : Type} (P Q : Matrix (Payload H) K ℂ) :
    evaluate (oracle U) (rewind F n) * column P Q =
      column (((lifted U F)ᴴ ^ n) * P) Q := by
  induction n with
  | zero => simp [rewind,evaluate]
  | succ n ih =>
    rw [rewind,evaluate_append,Matrix.mul_assoc,ih,retreat,evaluate,instructionMatrix,
      evaluate_append,evaluate_adjointCircuit,shift_eval hu,controlOracle_adjoint,
      evaluate,instructionMatrix,evaluate,Matrix.mul_one,Matrix.mul_assoc,
      Matrix.mul_assoc,swap_column,control_column,swap_column,pow_succ',Matrix.mul_assoc]

end Qatlib.Papers.RepeatedLind23.MainResults.Direct
