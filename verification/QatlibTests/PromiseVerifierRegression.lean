/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.WitnessClasses.PromiseVerifier.UniformDecision

/-!
# Promise verifier regression

A CNOT from a one-qubit witness into the clean output accepts the one witness and
rejects the zero witness. An empty gate word rejects every witness density matrix,
including a concrete maximally mixed witness. These examples exercise the public
API from an ordinary module.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.WitnessClasses.PromiseVerifier
open scoped ComplexOrder

/-- Two different finite words form the YES and NO sides of a promise problem. -/
private def examplePromise : PromiseProblem where
  yes := {[]}
  no := {[false]}
  disjoint := by simp

/-- A legal verifier with a single witness-control CNOT and one output wire. -/
private def copyWitness : VerifierCircuit 0 where
  witness := 1
  scratch := 0
  gates := [.cx 0 1]
  legal := by decide

/-- A verifier whose zero-initialized output is never modified. -/
private def rejectWitness : VerifierCircuit 1 where
  witness := 1
  scratch := 0
  gates := []
  legal := rfl

/-- Copying a computational-basis witness into the output measures exactly its bit. -/
private theorem copyWitness_accept (b : Bool) :
    copyWitness.accept (fun _ => false) (basisWitness (fun _ => b)) =
      (if b then 1 else 0) := by
  rw [VerifierCircuit.accept, VerifierCircuit.probability_basis]
  let y : Reg 2 := copyWitness.cleanLabel (fun _ => false) (fun _ => b)
  change MeasureProb (Run 1 (finiteCodeCircuit 2 [.cx 0 1]) (Ket y))
    (copyWitness.outcome true) = _
  simp only [finiteCodeCircuit, List.map_cons, List.map_nil, run_gate, run_nil]
  have hne : (0 : Fin 2) ≠ 1 := by decide
  change MeasureProb (ApplyGate (cnotGate 2 0 1) (Ket y)) (copyWitness.outcome true) = _
  rw [applyGate_cnotGate_ket _ _ _ hne y]
  have hy0 : y (0 : Fin 2) = b := rfl
  have hy1 : y (1 : Fin 2) = false := rfl
  have hbit :
      (Function.update y (1 : Fin 2) (y 1 ^^ y 0)) (Fin.last 1) = b := by
    change Function.update y (1 : Fin 2) (y 1 ^^ y 0) 1 = b
    simp [hy0, hy1]
  let output : Reg 2 := Function.update y (1 : Fin 2) (y 1 ^^ y 0)
  let event : Finset (Reg 2) := Finset.univ.filter (fun label => label (Fin.last 1) = true)
  change MeasureProb (Ket output) event = _
  have hmem : output ∈ event ↔ b = true := by
    simp only [event, Finset.mem_filter, Finset.mem_univ, true_and]
    exact congrArg (fun bit => bit = true) hbit |>.to_iff
  simp only [MeasureProb, bornProb_ket, Finset.sum_ite_eq', hmem]

/-- The YES circuit meets the completeness threshold and distinguishes the two witnesses. -/
example : ([] : List Bool) ∈ examplePromise.yes ∧
    (2 / 3 : ℝ) ≤ copyWitness.accept (fun _ => false) (basisWitness (fun _ => true)) ∧
    copyWitness.accept (fun _ => false) (basisWitness (fun _ => false)) = 0 := by
  refine ⟨rfl, ?_, copyWitness_accept false⟩
  rw [copyWitness_accept true]
  norm_num

/-- The NO circuit rejects every density witness on the nonempty NO input. -/
private theorem rejectWitness_accept (ρ : DensityWitness 1) :
    rejectWitness.accept (fun _ => false) ρ = 0 := by
  unfold VerifierCircuit.accept VerifierCircuit.probability
  apply Finset.sum_eq_zero
  intro y hy
  have hbit := (Finset.mem_filter.mp hy).2
  let label : Reg 3 := y
  let initial : Matrix (Reg 3) (Reg 3) ℂ := (rejectWitness.initialize (fun _ => false) ρ).val
  let identity : Matrix (Reg 3) (Reg 3) ℂ := 1
  have hid : identity * initial * identityᴴ = initial := by
    change (1 : Matrix (Reg 3) (Reg 3) ℂ) * initial * (1 : Matrix (Reg 3) (Reg 3) ℂ)ᴴ = initial
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  change ((identity * initial * identityᴴ) label label).re = 0
  rw [hid]
  simpa only [Complex.zero_re] using
    congrArg Complex.re
      (rejectWitness.initialize_output_one_row (fun _ => false) ρ y y hbit)

/-- The maximally mixed density matrix on the two witness basis labels. -/
private noncomputable def mixedWitness : DensityWitness 1 := by
  refine ⟨Matrix.diagonal (fun _ => (1 / 2 : ℂ)), ?_, ?_⟩
  · exact Matrix.posSemidef_diagonal_iff.mpr fun _ => by
      rw [Complex.nonneg_iff]
      norm_num
  · rw [Matrix.trace_diagonal, Finset.sum_const, nsmul_eq_mul]
    norm_num [Reg, Fintype.card_fun]

/-- The NO verifier obeys soundness for a mixed witness, and its readout remains normalized. -/
example : ([false] : List Bool) ∈ examplePromise.no ∧
    rejectWitness.accept (fun _ => false) mixedWitness ≤ (1 / 3 : ℝ) ∧
    rejectWitness.probability (fun _ => false) mixedWitness false = 1 := by
  have h := rejectWitness.probability_total (fun _ => false) mixedWitness
  change _ + rejectWitness.accept (fun _ => false) mixedWitness = 1 at h
  rw [rejectWitness_accept] at h ⊢
  exact ⟨rfl, by norm_num, by simpa using h⟩

#print axioms VerifierCircuit.cleanFrame_isometry
#print axioms VerifierCircuit.cleanLabel_scratch
#print axioms VerifierCircuit.initialize_entry
#print axioms VerifierCircuit.initialize_zero_row
#print axioms VerifierCircuit.outputState
#print axioms VerifierCircuit.probability_total
#print axioms VerifierCircuit.probability_basis
#print axioms VerifierCircuit.accept_bounds
#print axioms VerifierCircuit.acceptEffect_posSemidef
#print axioms VerifierCircuit.accept_eq_trace
#print axioms UniformVerifier.actual_gate_budget
#print axioms VerifierCircuit.description_injective
#print axioms QMA
#print axioms QCMA
#print axioms copyWitness_accept
#print axioms rejectWitness_accept
#print axioms mixedWitness
