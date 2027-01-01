/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.BondEmbedding
public import Qatlib.Concepts.Execution.Cost.Reflection.Counts

/-!
# Addressed gate lists for two-site Hamiltonians

Appendix X of [GroundDBrak24] uses local rotations and CNOT gates for the
XXZ and Ising interactions. The lists below use the register gate model of
`LocalReflectionGates`. The first listed gate acts first. Counting the pair
instructions and interpreting the same list gives both the cost and the
exact operator on the entire register.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.BondProgram

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab (phaseS phaseS_unitary pauli_adjoint)
open Qatlib.Concepts.CostModels.Reflection (count pair)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionLift)
open Qatlib.Papers.ManyBodySim96.MainResults (evolution_partitionLift partitionLift_mul)
open Qatlib.Papers.GroundDBrak24.MainResults.BondMatrices
open Qatlib.Papers.GroundDBrak24.MainResults.BondEmbedding

variable {n : ℕ} {a b : Fin n}

/-- An XXZ bond assembled from the local phase gates, three one-site
Hamiltonian pulses and the Hadamard change of basis on the target. -/
def xxzWord (a b : Fin n) (Δ t : ℝ) : List (ReflectionGate n) :=
  [.inl (a, phaseS), .inl (b, phaseSᴴ), .inr (a, b), .inl (b, phaseS),
   .inl (a, HamiltonianEvolution PauliX (-t)),
   .inl (b, Hadamard), .inr (a, b), .inl (b, Hadamard),
   .inl (b, HamiltonianEvolution ((Δ : ℂ) • PauliZ) t),
   .inl (a, HamiltonianEvolution PauliX t), .inr (a, b)]

/-- A transverse-field Ising interaction, with the local pulse on the control. -/
def transverseWord (a b : Fin n) (B t : ℝ) : List (ReflectionGate n) :=
  [.inr (a, b), .inl (a, HamiltonianEvolution (PauliX + (B : ℂ) • PauliZ) t), .inr (a, b)]

/-- A diagonal Ising interaction, with the local pulse on the target. -/
def zzWord (a b : Fin n) (t : ℝ) : List (ReflectionGate n) :=
  [.inr (a, b), .inl (b, HamiltonianEvolution PauliZ t), .inr (a, b)]

private theorem phase_adjoint : phaseSᴴ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp phaseS_unitary

private theorem xxz_legal (h : a ≠ b) (Δ t : ℝ) : reflectionLegal (xxzWord a b Δ t) := by
  have hx : PauliX.IsHermitian := pauli_adjoint 1
  have hz : PauliZ.IsHermitian := pauliZ_conjTranspose
  have hΔ : ((Δ : ℂ) • PauliZ).IsHermitian := hz.smul (by simp [IsSelfAdjoint])
  simp [xxzWord, reflectionLegal, reflectionGateLegal, phaseS_unitary, phase_adjoint,
    hadamard_unitary, hamiltonianEvolution_unitary hx, h]
  simpa using hamiltonianEvolution_unitary hΔ t

/-- The XXZ gate list is legal, has three controlled NOT gates among eleven
instructions and realizes the entire bond exponential. This includes the
periodic endpoint pair and all real anisotropies. -/
theorem xxz_execution (h : a ≠ b) (Δ t : ℝ) :
    reflectionLegal (xxzWord a b Δ t) ∧
    count pair (xxzWord a b Δ t) = 3 ∧ (xxzWord a b Δ t).length = 11 ∧
    reflectionProgramMatrix (xxzWord a b Δ t) =
      HamiltonianEvolution (partitionLift (splitPair h) (xxz Δ)) t := by
  refine ⟨xxz_legal h Δ t, rfl, rfl, ?_⟩
  rw [evolution_partitionLift, xxz_evolution, ← cz_from_cnot, ← first_mul_second]
  simp only [partitionLift_mul, pair_cnot, pair_first, pair_second, xxzWord,
    reflectionProgramMatrix, reflectionGateMatrix, one_mul, mul_assoc]

/-- Equation (58) on an addressed pair of wires. The three instructions
consist of two controlled NOT gates and one single-qubit unitary. -/
theorem transverse_execution (h : a ≠ b) (B t : ℝ) :
    reflectionLegal (transverseWord a b B t) ∧
    count pair (transverseWord a b B t) = 2 ∧ (transverseWord a b B t).length = 3 ∧
    reflectionProgramMatrix (transverseWord a b B t) =
      HamiltonianEvolution (partitionLift (splitPair h) (transverse B)) t := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · simp [transverseWord, reflectionLegal, reflectionGateLegal, h]
    simpa using hamiltonianEvolution_unitary (field_hermitian B) t
  · rw [evolution_partitionLift, transverse_evolution]
    simp only [partitionLift_mul, pair_cnot, pair_first, transverseWord,
      reflectionProgramMatrix, reflectionGateMatrix, one_mul]

/-- Equation (60) on an addressed pair of wires. The three instructions
consist of two controlled NOT gates and a single-qubit `Z` rotation. -/
theorem zz_execution (h : a ≠ b) (t : ℝ) :
    reflectionLegal (zzWord a b t) ∧ count pair (zzWord a b t) = 2 ∧
    (zzWord a b t).length = 3 ∧
    reflectionProgramMatrix (zzWord a b t) =
      HamiltonianEvolution (partitionLift (splitPair h) (PauliZ ⊗ₖ PauliZ)) t := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · have hz : PauliZ.IsHermitian := pauliZ_conjTranspose
    simp [zzWord, reflectionLegal, reflectionGateLegal, h, hamiltonianEvolution_unitary hz]
  · rw [evolution_partitionLift, zz_evolution]
    simp only [partitionLift_mul, pair_cnot, pair_second, zzWord,
      reflectionProgramMatrix, reflectionGateMatrix, one_mul]

end Qatlib.Papers.GroundDBrak24.MainResults.BondProgram
