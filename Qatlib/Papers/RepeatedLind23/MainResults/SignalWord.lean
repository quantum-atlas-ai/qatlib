/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalCircuit

@[expose] public section

/-!
# Expanding signal queries into PREPARE and SELECT

Both query directions use the same initial and final preparation gates.
The middle instruction selects a unitary or its adjoint.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open scoped Kronecker ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H]

theorem oracle_mul (U V : Matrix H H ℂ) :
    oracle (U * V) = oracle U * oracle V := by
  rw [oracle, oracle, oracle, tensorGate_mul, Matrix.one_mul, controlOracle_mul,
    parallelOracle_eq_kronecker, parallelOracle_eq_kronecker, parallelOracle_eq_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype H] in
theorem oracle_adjoint (U : Matrix H H ℂ) :
    oracle Uᴴ = (oracle U)ᴴ := by
  simp only [oracle, tensorGate_conjTranspose, Matrix.conjTranspose_one,
    controlOracle_adjoint, parallelOracle_adjoint]

/-- Replace each occurrence of the conjugated SELECT, in matrix-product order. -/
def expand (P : Matrix H H ℂ) :
    List (AdjointStep (Host H)) → List (AdjointStep (Host H))
  | [] => []
  | .gate V :: cs => .gate V :: expand P cs
  | .forward :: cs => .gate (oracle P)ᴴ :: .forward :: .gate (oracle P) :: expand P cs
  | .backward :: cs => .gate (oracle P)ᴴ :: .backward :: .gate (oracle P) :: expand P cs

theorem expand_eval (P S : Matrix H H ℂ) (cs : List (AdjointStep (Host H))) :
    evaluate (oracle S) (expand P cs) = evaluate (oracle (Pᴴ * S * P)) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp only [expand, evaluate, instructionMatrix, ih, oracle_mul, oracle_adjoint,
      Matrix.mul_assoc, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

omit [Fintype H] in

/-- The SELECT count stays fixed. The additional gates are exactly the two
controlled preparations inserted at each former block query. -/
theorem expand_counts (P : Matrix H H ℂ) (cs : List (AdjointStep (Host H))) :
    adjointQueryCount (expand P cs) = adjointQueryCount cs ∧
    adjointGateCount (expand P cs) = adjointGateCount cs + 2 * adjointQueryCount cs := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases c <;> simp only [expand, adjointQueryCount, adjointGateCount, ih.1, ih.2] <;>
      exact ⟨trivial,by omega⟩

theorem expand_unitary {P : Matrix H H ℂ} (hP : P ∈ Matrix.unitaryGroup H ℂ)
    {cs : List (AdjointStep (Host H))} (hw : WellFormedAdjointCircuit cs) :
    WellFormedAdjointCircuit (expand P cs) := by
  have hu : oracle P ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (one_mem _) (controlOracle_unitary (parallelOracle_unitary hP))
  have hv : (oracle P)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    exact Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hu
  induction cs with
  | nil => simp [expand]
  | cons c cs ih =>
    cases c <;> simp [expand, hu, hv] at hw ⊢
    · exact ⟨hw.1,ih hw.2⟩
    · exact ih hw
    · exact ih hw

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
