/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.BondProgram
public import Qatlib.Concepts.Circuit.Measurement.MbqcFlow.FlowDecision.RegisterCZ

/-!
# Counting actual controlled-Z instructions

The resource convention in Appendix IX of [GroundDBrak24] counts controlled
Z gates. The bond circuits of Appendix X use controlled NOT gates. Replacing
each such gate by a controlled Z between target Hadamards gives an addressed
circuit with the same matrix and exactly the same number of entanglers.
These are counts before any gate cancellation or routing.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.GroundDBrak24.MainResults.BondCZ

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

open Qatlib.Concepts.MbqcFlow.FlowDecision (networkCzGateB)
open Qatlib.Papers.GroundDBrak24.MainResults.BondProgram

/-- The controlled phase on the two chosen bits is precisely the diagonal
controlled-Z gate on the register. -/
theorem pair_cz (h : a ≠ b) : partitionLift (splitPair h) cz = networkCzGateB a b := by
  ext x y
  rw [pair_entry, cz, networkCzGateB, diagonal_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst y
    simp
  rw [ite_eq_right hxy]
  by_cases hr : ∀ i, i ≠ a → i ≠ b → x i = y i
  · rw [ite_eq_left hr]
    apply ite_eq_right
    intro hp
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    apply hxy
    funext i
    by_cases hi : i = a
    · exact hi.symm ▸ ha
    by_cases hj : i = b
    · exact hj.symm ▸ hb
    exact hr i hi hj
  · exact ite_eq_right hr

/-- Two target Hadamards change the controlled phase into a controlled NOT. -/
theorem cnot_from_cz (h : a ≠ b) :
    wireGate n b Hadamard * networkCzGateB a b * wireGate n b Hadamard = cnotGate n a b := by
  have hc := congrArg (partitionLift (splitPair h)) cz_from_cnot
  rw [partitionLift_mul, partitionLift_mul, pair_second, pair_cnot, pair_cz] at hc
  have hh : wireGate n b Hadamard * wireGate n b Hadamard = 1 := by
    rw [wireGate_mul, hadamard_mul_self, wireGate_one]
  rw [← hc, ← mul_assoc, ← mul_assoc, hh, one_mul, mul_assoc, hh, mul_one]

/-- The instruction vocabulary consists of one-qubit gates and controlled Z. -/
inductive Instruction (n : ℕ)
  | localGate (wire : Fin n) (U : Qubit)
  | controlledZ (control target : Fin n)

/-- Single-qubit gates must be unitary and a controlled Z needs two distinct wires. -/
def Legal : Instruction n → Prop
  | .localGate _ U => U ∈ Matrix.unitaryGroup Bool ℂ
  | .controlledZ i j => i ≠ j

/-- Execute a controlled-Z circuit with the first listed operation acting first. -/
def program : List (Instruction n) → Matrix (Reg n) (Reg n) ℂ
  | [] => 1
  | .localGate i U :: gs => program gs * wireGate n i U
  | .controlledZ i j :: gs => program gs * networkCzGateB i j

/-- Count only the actual controlled-Z entries of the emitted list. -/
def czCount : List (Instruction n) → ℕ
  | [] => 0
  | .localGate _ _ :: gs => czCount gs
  | .controlledZ _ _ :: gs => czCount gs + 1

/-- Translate a local CNOT circuit to local unitaries and controlled-Z gates. -/
def translate : List (ReflectionGate n) → List (Instruction n)
  | [] => []
  | .inl (i,U) :: gs => .localGate i U :: translate gs
  | .inr (i,j) :: gs =>
      .localGate j Hadamard :: .controlledZ i j :: .localGate j Hadamard :: translate gs

/-- Every legal addressed program has the same action on arbitrary input
states after translation. Each pair instruction produces one controlled Z
and two additional single-wire instructions. -/
theorem translate_spec {gs : List (ReflectionGate n)} (hg : reflectionLegal gs) :
    (∀ g ∈ translate gs, Legal g) ∧
    program (translate gs) = reflectionProgramMatrix gs ∧
    czCount (translate gs) = count pair gs ∧
    (translate gs).length = gs.length + 2 * count pair gs := by
  induction gs with
  | nil => simp [translate, program, reflectionProgramMatrix, czCount, count]
  | cons g gs ih =>
    obtain ⟨hl, he, hc, hn⟩ := ih (fun u hu => hg u (List.mem_cons_of_mem _ hu))
    have h := hg g List.mem_cons_self
    rcases g with ⟨i,U⟩ | ⟨i,j⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [translate, List.forall_mem_cons, Legal]
        exact ⟨h, hl⟩
      · rw [translate, program, he, reflectionProgramMatrix, reflectionGateMatrix]
      · simpa only [translate, czCount, count, List.map_cons, List.sum_cons, pair, zero_add]
          using hc
      · simp only [translate, List.length_cons, hn, count, List.map_cons, List.sum_cons, pair]
        omega
    · have hij : i ≠ j := h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [translate, List.forall_mem_cons, Legal]
        exact ⟨hadamard_unitary, hij, hadamard_unitary, hl⟩
      · rw [translate, program, program, program, he, reflectionProgramMatrix, reflectionGateMatrix,
          mul_assoc, mul_assoc, ← mul_assoc (wireGate n j Hadamard), cnot_from_cz hij]
      · simp only [translate, czCount, hc, count, List.map_cons, List.sum_cons, pair]
        omega
      · simp only [translate, List.length_cons, hn, count, List.map_cons, List.sum_cons, pair]
        omega

/-- In the controlled-Z vocabulary the exact XXZ factor still costs three
entanglers, and each of the two specialized Ising factors costs two. -/
theorem bond_cz_counts (a b : Fin n) (Δ B t : ℝ) :
    czCount (translate (xxzWord a b Δ t)) = 3 ∧
    czCount (translate (transverseWord a b B t)) = 2 ∧
    czCount (translate (zzWord a b t)) = 2 :=
  ⟨rfl, rfl, rfl⟩

end Qatlib.Papers.GroundDBrak24.MainResults.BondCZ
