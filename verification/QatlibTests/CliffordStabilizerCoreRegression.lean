/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordStabilizerExt

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality

namespace QatlibTests.CliffordStabilizerCoreRegression
open Qatlib.Concepts.PauliClifford.PauliAlgebra.Row
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace

/-! # Pauli-branch consumers for full phases, genuine Bell gate words, and code densities -/

noncomputable section

namespace Qatlib.Stage.CliffordStabilizer.Regression

open scoped BigOperators Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliAlgebra
open Qatlib.Concepts.PauliClifford.PauliAlgebra.PauliCliffordLawsProofs
open Qatlib.Concepts.PauliClifford.PauliAlgebra.CliffordTableauConstruction
open Qatlib.Concepts.PauliClifford.PauliAlgebra.StabilizerDesign
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Matrix

def bellGates : List (CliffordGate 2) := [.H 0,.CNOT 0 1]

/-- Verifies the `bellGates_legal` regression under its original hypotheses. -/
theorem bellGates_legal : ∀ g ∈ bellGates, legalGate g := by simp [bellGates,legalGate]
def bell : Tableau 2 2 := run bellGates (zeroTableau 2)
def XX : PauliElem 2 := ⟨fun _ => .X,0⟩
def ZZ : PauliElem 2 := ⟨fun _ => .Z,0⟩
def ZI : PauliElem 2 := ⟨fun i => if i=0 then .Z else .I,0⟩

/-- Certifies the Hermitian phase of the test Pauli. -/
private theorem ZI_herm : IsHermitianPauli ZI := Or.inl rfl
def IZ : PauliElem 2 := ⟨fun i => if i=1 then .Z else .I,0⟩
def minusYY : PauliElem 2 := ⟨fun _ => .Y,2⟩

/-- Verifies the `bell_generators` regression under its original hypotheses. -/
theorem bell_generators : tableauGenerators bell = [XX,ZZ] := by decide +kernel

/-- The product row of the Bell tableau is indeed −YY; the phase correction of the CNOT
cannot be dropped. -/
example : ((bell 0).mul (bell 1)).decode = minusYY := by decide +kernel

def oddXZ : Row 2 := encode ⟨fun i => if i=0 then .X else .Z,1⟩

/-- A general Pauli row keeps its ±i phase; CNOT conjugates iXZ into −iYY. -/
example : (oddXZ.update (.CNOT 0 1)).decode.phase = 3 := by decide +kernel
example (i : Fin 2) : (oddXZ.update (.CNOT 0 1)).decode.word i = .Y := by
  fin_cases i <;> decide +kernel

example : op (oddXZ.update (.CNOT 0 1)).decode =
    cliffordGateOp 2 (.CNOT 0 1) * op oddXZ.decode * (cliffordGateOp 2 (.CNOT 0 1))ᴴ :=
  row_update_op _ (by simp [legalGate]) oddXZ

example : Qatlib.Foundations.PureStateMath.IsPureDensityOperator (codeDensity bell) :=
  pure_density_after_run _ (zero_tableau_consistent 2) (zero_tableau_independent 2) _ bellGates_legal

example : Module.finrank ℂ (codeSpace bell) = 1 := by
  exact finrank_codeSpace_run bellGates bellGates_legal (zeroTableau 2)
    (zero_tableau_consistent 2) (zero_tableau_independent 2)

example : minusI 2 ∉ generatedSubgroup (tableauGenerators bell) :=
  minusI_not_mem_run bellGates bellGates_legal (zeroTableau 2)
    (zero_tableau_consistent 2) (zero_tableau_independent 2)

/-- Normalized states of the full-rank output code are unique up to a unimodular phase; the
interface does not require re-providing output independence. -/
example (ψ φ : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 2)) (hψ : ψ ∈ codeSpace bell) (hφ : φ ∈ codeSpace bell)
    (hnψ : Qatlib.Foundations.PureStateMath.Normalized ψ) (hnφ : Qatlib.Foundations.PureStateMath.Normalized φ) : ∃ c : ℂ, ‖c‖=1 ∧ φ=c • ψ :=
  normalized_run_unique bellGates bellGates_legal (zeroTableau 2)
    (zero_tableau_consistent 2) (zero_tableau_independent 2) ψ φ hψ hφ hnψ hnφ

def emptyOne : Tableau 1 0 := fun i => Fin.elim0 i
def emptyRegister : Tableau 0 0 := fun i => Fin.elim0 i

example : codeDensityMatrix emptyOne = (1/2 : ℂ) • (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 1) (Qatlib.Foundations.PureStateMath.Reg 1) ℂ) := by
  simpa using codeDensityMatrix_empty_rows emptyOne

/-- With zero rows on one qubit the original projector form gives `I` with trace 2; the
correctly normalized density is `I/2`. -/
example : Matrix.trace (projectorAux (tableauGenerators emptyOne)) = 2 ∧
    Matrix.trace (codeDensityMatrix emptyOne) = 1 := by
  have hgs : tableauGenerators emptyOne = [] := by decide +kernel
  rw [hgs,projectorAux,codeDensityMatrix_empty_rows]
  norm_num [Matrix.trace_smul,Matrix.trace_one,Fintype.card_fun]

example : codeDensityMatrix emptyRegister = 1 := codeDensityMatrix_empty_register emptyRegister
example : Module.finrank ℂ (codeSpace emptyRegister) = 1 := finrank_empty_register emptyRegister

def singleZ : PauliElem 1 := ⟨fun _ => .Z,0⟩

/-- Certifies the Hermitian phase of the test Pauli. -/
private theorem singleZ_herm : IsHermitianPauli singleZ := Or.inl rfl

/-- On the maximally mixed state the actual Pauli instrument gives each branch probability
1/2. -/
example (b : Bool) : Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (pauliInstrument singleZ singleZ_herm)
    (codeDensity emptyOne) b = 1/2 := by
  unfold codeDensity
  rw [pauliInstrument_moment,codeDensityMatrix_empty_rows]
  have ht : Matrix.trace (op singleZ) = 0 :=
    trace_op_eq_zero_of_word_ne 1 singleZ ⟨0,by decide⟩
  simp only [pow_one,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,ht,smul_zero]
  cases b <;> norm_num [Matrix.trace_smul,Matrix.trace_one,Fintype.card_fun]

/-- On the same Bell run, the conjugated Pauli and the input measurement have the same
physical probability. -/
example (b : Bool) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (pauliInstrument (actionWord bellGates ZI)
      ((actionWord_hermitian_iff bellGates ZI).mpr (Or.inl rfl))) (codeDensity bell) b =
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (pauliInstrument ZI ZI_herm) (codeDensity (zeroTableau 2)) b :=
  pauliInstrument_run_probability bellGates bellGates_legal (zeroTableau 2) ZI (Or.inl rfl) b

/-- The expectation of ZI on the Bell state is zero; each of the four terms of the generated
group contributes a nontrivial Pauli. -/
theorem bell_ZI_moment : Matrix.trace (op ZI * projectorAux [XX,ZZ]) = 0 := by
  apply trace_op_mul_projectorAux_eq_zero [XX,ZZ] ZI
  intro mask hm
  cases mask with
  | nil => simp at hm
  | cons a rest =>
      cases rest with
      | nil => simp at hm
      | cons b rest =>
          cases rest with
          | cons c rest => simp at hm
          | nil => cases a <;> cases b <;> decide +kernel

/-- Measuring ZI on the same actual Bell code density, the two genuine instrument branches
each give 1/2. -/
example (b : Bool) : Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (pauliInstrument ZI ZI_herm) (codeDensity bell) b = 1/2 := by
  have ht : Matrix.trace (codeDensityMatrix bell) = 1 := by
    unfold bell
    rw [codeDensityMatrix_run_covariance bellGates bellGates_legal,
      conjugate_trace _ (Uword_unitary bellGates bellGates_legal)]
    exact codeDensityMatrix_trace _ (zero_tableau_consistent 2) (zero_tableau_independent 2)
  rw [codeDensityMatrix_full,bell_generators] at ht
  unfold codeDensity
  rw [pauliInstrument_moment,codeDensityMatrix_full,bell_generators,ht,bell_ZI_moment]
  cases b <;> norm_num

end Qatlib.Stage.CliffordStabilizer.Regression

end

end QatlibTests.CliffordStabilizerCoreRegression
