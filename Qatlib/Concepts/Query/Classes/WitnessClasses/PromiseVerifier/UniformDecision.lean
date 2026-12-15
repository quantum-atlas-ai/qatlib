/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Classes.WitnessClasses.PromiseVerifier.CleanBorn
public import Qatlib.Concepts.Query.Classes.UniformBqp.Phi3Compile.NativeUniformEmitterCodec

@[expose] public section

/-!
# Uniform QMA and QCMA promise verifiers

Inputs are arbitrary finite Boolean words. A single deterministic finite-control bit-tape
machine emits the full register and gate description on every input, including inputs outside
the promise. A single polynomial bounds witness width, workspace width, gate count and
worst-case emission time. The two classes use the same fixed finite gate vocabulary and Born
readout, with either density matrices or computational-basis labels as witnesses.

The predicates describe unrelativized verifiers over this gate vocabulary. They include no
gate-set invariance, amplification, or oracle separation statement.
-/

namespace Qatlib.Concepts.WitnessClasses.PromiseVerifier

open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.Phi3Compile
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false

/-- YES and NO are disjoint sets of finite Boolean words, with no bound on input length. -/
structure PromiseProblem where
  yes : Set (List Bool)
  no : Set (List Bool)
  disjoint : Disjoint yes no

/-- A gate instruction is represented by a tag and two addresses. Unary gates use zero
in the unused address field. -/
def gateFields : FiniteGateCode → List ℕ
  | .h w => [0, w, 0]
  | .x w => [1, w, 0]
  | .t w => [2, w, 0]
  | .tdg w => [3, w, 0]
  | .cx c t => [4, c, t]

/-- Consecutive triples uniquely determine the original gate word. -/
private theorem gate_word_fields_injective :
    Function.Injective (List.flatMap gateFields) := by
  intro gs hs h
  induction gs generalizing hs with
  | nil =>
    cases hs with
    | nil => rfl
    | cons g gs => cases g <;> simp [gateFields] at h
  | cons g gs ih =>
    cases hs with
    | nil => cases g <;> simp [gateFields] at h
    | cons g' gs' =>
      cases g <;> cases g' <;> simp [gateFields] at h ⊢ <;> first
      | exact ⟨h.1, ih h.2⟩
      | exact ⟨⟨h.1, h.2.1⟩, ih h.2.2⟩

/-- A self-delimiting description of both register widths and the complete ordered gate word.
The input width comes from the source word and the designated output wire is always last. -/
def VerifierCircuit.description {n : ℕ} (V : VerifierCircuit n) : List Bool :=
  natSelfCodesCode (V.witness :: V.scratch :: V.gates.flatMap gateFields)

/-- At fixed input width the emitted word identifies the entire legal verifier circuit. -/
theorem VerifierCircuit.description_injective (n : ℕ) :
    Function.Injective (VerifierCircuit.description (n := n)) := by
  intro V W h
  have hfields := natSelfCodesCode_injective h
  cases V
  cases W
  simp only [List.cons.injEq] at hfields
  obtain ⟨rfl, rfl, hword⟩ := hfields
  cases gate_word_fields_injective hword
  rfl

/-- A uniform family of verifiers has one finite bit-tape compiler and one polynomial resource
bound. Workspace counts the scratch wires and the output. The compiler halts with an exact
description on its right tape for every source word. -/
structure UniformVerifier where
  circuit : (x : List Bool) → VerifierCircuit x.length
  states : ℕ
  emitter : Turing.TM0.Machine (Option Bool) (Fin (states + 1))
  coefficient : ℕ
  degree : ℕ
  emits : ∀ x, TM0EmitsPoly emitter coefficient degree x (circuit x).description
  witness_le : ∀ x, (circuit x).witness ≤ coefficient * (x.length + degree) ^ degree + coefficient
  workspace_le : ∀ x,
    (circuit x).scratch + 1 ≤ coefficient * (x.length + degree) ^ degree + coefficient
  gates_le : ∀ x,
    (circuit x).gates.length ≤ coefficient * (x.length + degree) ^ degree + coefficient

/-- The common bound on widths, gate count and deterministic compiler step budget. -/
def UniformVerifier.budget (V : UniformVerifier) (n : ℕ) : ℕ :=
  V.coefficient * (n + V.degree) ^ V.degree + V.coefficient

/-- The actual compiled circuit has no oracles and stays within the uniform gate budget. -/
theorem UniformVerifier.actual_gate_budget (V : UniformVerifier) (x : List Bool) :
    let C := finiteCodeCircuit (V.circuit x).width (V.circuit x).gates
    QueryCount C = 0 ∧ GateCount C ≤ V.budget x.length := by
  obtain ⟨hq, hg⟩ := finiteCodeCircuit_counts (V.circuit x).width (V.circuit x).gates
  exact ⟨hq, hg.le.trans (V.gates_le x)⟩

/-- Evaluate the actual verifier on a Boolean word and its supplied density witness. -/
noncomputable def UniformVerifier.accept (V : UniformVerifier) (x : List Bool)
    (ρ : DensityWitness (V.circuit x).witness) : ℝ :=
  (V.circuit x).accept x.get ρ

/-- Completeness and soundness at the specified thresholds for arbitrary density witnesses. -/
def UniformVerifier.DecidesQuantum (V : UniformVerifier) (P : PromiseProblem)
    (completeness soundness : ℝ) : Prop :=
  (∀ x ∈ P.yes, ∃ ρ, completeness ≤ V.accept x ρ) ∧
  (∀ x ∈ P.no, ∀ ρ, V.accept x ρ ≤ soundness)

/-- Completeness and soundness at the specified thresholds for classical bit-string witnesses,
encoded as computational-basis density matrices. -/
def UniformVerifier.DecidesClassical (V : UniformVerifier) (P : PromiseProblem)
    (completeness soundness : ℝ) : Prop :=
  (∀ x ∈ P.yes, ∃ z : Reg (V.circuit x).witness, completeness ≤ V.accept x (basisWitness z)) ∧
  (∀ x ∈ P.no, ∀ z : Reg (V.circuit x).witness, V.accept x (basisWitness z) ≤ soundness)

/-- QMA over the fixed gate vocabulary with completeness two thirds and soundness one third. -/
def QMA (P : PromiseProblem) : Prop :=
  ∃ V : UniformVerifier, V.DecidesQuantum P (2 / 3) (1 / 3)

/-- QCMA over the fixed gate vocabulary with completeness two thirds and soundness one third. -/
def QCMA (P : PromiseProblem) : Prop :=
  ∃ V : UniformVerifier, V.DecidesClassical P (2 / 3) (1 / 3)

end Qatlib.Concepts.WitnessClasses.PromiseVerifier
