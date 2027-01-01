/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QImagTime19.MainResults.Resource.Givens.Factors

@[expose] public section

/-!
# A computed six-gate table for a singly controlled qubit

Use both control identities of `Qubit.factors_spec` in the existing
wire semantics of `MultiKnownQubitControl`. The adjoint program has
the same gate count and uses only real sign changes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.Resource.Givens

open Matrix
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.GateVocab

open Qatlib.Foundations.PureStateMath.BornBridge

variable {N : ℕ} {c t : Fin N} {U : Matrix Bool Bool ℂ}

/-- A controlled gate, including the phase gate on the control. -/
def single (c t : Fin N) (U : Matrix Bool Bool ℂ) :
    DenseElimination.Run (List (ReflectionGate N)) :=
  (Qubit.factors U).bind fun p =>
    ⟨[.inl (t,p.2.2.2), .inr (c,t), .inl (t,p.2.2.1), .inr (c,t),
      .inl (t,p.2.1), .inl (c,diagonal fun i => if i then p.1 else 1)],0⟩

theorem single_work (c t : Fin N) (U : Matrix Bool Bool ℂ) : (single c t U).work ≤ 417 :=
  Qubit.factors_work U

theorem single_length (c t : Fin N) (U : Matrix Bool Bool ℂ) : (single c t U).value.length = 6 :=
  rfl

theorem single_legal (hct : c ≠ t) (hU : U ∈ unitaryGroup Bool ℂ) :
    reflectionLegal (single c t U).value := by
  obtain ⟨hw,hP,hQ,hR,-,-⟩ := Qubit.factors_spec hU
  intro g hg
  simp only [single, DenseElimination.Run.bind, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hR
  · exact hct
  · exact hQ
  · exact hct
  · exact hP
  · apply diagonal_mem_unitaryGroup
    intro i
    cases i
    · exact norm_one
    · exact hw

/-- Coherent action on an arbitrary target state for a fixed value
of all other bits. -/
theorem single_action (hct : c ≠ t) (hU : U ∈ unitaryGroup Bool ℂ)
    (x : Reg N) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile (single c t U).value)
      (multiWireState t x φ) = multiWireState t x (ApplyGate (if x c then U else 1) φ) := by
  obtain ⟨-, -, -, -, h0, h1⟩ := Qubit.factors_spec hU
  simp only [single, DenseElimination.Run.bind, reflectionCompile, List.map_cons, List.map_nil,
    run_gate, run_nil, reflectionGateMatrix]
  rw [multiWireState_single, multiWireState_cnot c t hct, multiWireState_single,
    multiWireState_cnot c t hct, multiWireState_single, multiWireState_phase c t hct]
  cases hx : x c
  · simp only [Bool.false_eq_true, ite_false, one_smul, ← applyGate_mul, Matrix.one_mul]
    rw [← Matrix.mul_assoc, h0]
  · simp only [ite_true]
    rw [← multiWireState_smul]
    simp only [← applyGate_mul]
    rw [← applyGate_smul]
    congr 2
    simpa only [Matrix.mul_assoc] using! h1

/-- The adjoint of this same table applies the adjoint block.
Conjugating the four two-by-two gates costs at most sixteen real
negations. Both CNOTs are self-adjoint. -/
theorem single_adjoint_action (hct : c ≠ t) (hU : U ∈ unitaryGroup Bool ℂ)
    (x : Reg N) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ)
      (reflectionCompile (reflectionAdjoint (single c t U).value))
      (multiWireState t x φ) = multiWireState t x (ApplyGate (if x c then Uᴴ else 1) φ) := by
  have h := single_action hct hU x (ApplyGate (if x c then Uᴴ else 1) φ)
  have hx : (if x c then U else 1) * (if x c then Uᴴ else 1) = 1 := by
    split
    · exact hU.2
    · exact Matrix.one_mul _
  rw [← applyGate_mul, hx, applyGate_one, run_reflectionCompile] at h
  have hl := single_legal hct hU
  have hp := reflectionProgramMatrix_unitary _ hl
  rw [run_reflectionCompile, reflectionAdjoint_matrix _ hl, ← h, ← applyGate_mul,
    show (reflectionProgramMatrix (single c t U).value)ᴴ *
      reflectionProgramMatrix (single c t U).value = 1 from hp.1, applyGate_one]

end Qatlib.Papers.QImagTime19.MainResults.Resource.Givens
