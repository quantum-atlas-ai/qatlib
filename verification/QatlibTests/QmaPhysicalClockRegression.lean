/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LocalHam06.MainResults.QmaCompleteness
public import Mathlib.Tactic.NormNum.NatSqrt

@[expose] public section

open Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.WalshMoment.Forrelation.QmaVerifierSpectralForrelationSepa Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.WalshMoment.Forrelation.SpectralForrelationBasicsSepa Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QmaCompleteness.HistoryHam
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Papers.LocalHam06.MainResults

/-! # Strict consumer for genuine physical clocks, native integer tables, and full-space soundness -/
namespace Tests.QmaPhysicalClockRegression
open Matrix
open scoped Classical
set_option autoImplicit false
noncomputable section

example (c : Clock 0) : atStart c ∧ atEnd c := by simp [atStart,atEnd,bit]

example : hop (0:Fin 1) (fun _ => true) (fun _ => false)=1 := by
  simp [hop,Post,Pre,bit,Outside]

def illegalClock : Clock 2:=fun i => decide (i.val=1)

example : ¬LegalClock illegalClock := by
  intro h
  have hh:=h (0:Fin 2) 1 (by decide) (by decide)
  norm_num [illegalClock] at hh

example : clockPenalty 2 illegalClock illegalClock=1 := by
  have hc : (violations illegalClock).card=1:=by decide
  simp only [clockPenalty,Matrix.diagonal_apply_eq,hc,Nat.cast_one]

-- These results execute the actual integer generators, without borrowing real-valued floor or native_decide.
private theorem rootNumerators_two : rootPosNumerator 2=3 ∧ rootNegNumerator 2=(-3:ℤ) := by
  norm_num [rootPosNumerator,rootNegNumerator,ceilSqrtNative]

example : rawCoeff 1 2 (.h 0) (fun _ => true) (fun _ => true)=(-3,0) := by
  simp [rawCoeff,rawTag,oneWireTag,outsideEq,hCell,atomNumerator,rootNumerators_two.2]
example : rawCoeff 1 2 (.t 0) (fun _ => true) (fun _ => true)=(3,3) := by
  simp [rawCoeff,rawTag,oneWireTag,outsideEq,tCell,atomNumerator,rootNumerators_two.1]
example : rawCoeff 1 2 (.tdg 0) (fun _ => true) (fun _ => true)=(3,-3) := by
  simp [rawCoeff,rawTag,oneWireTag,outsideEq,tdgCell,atomNumerator,rootNumerators_two]
example : rawCoeff 2 2 (.cx 1 0) (fun _ => true) (fun i => decide (i.val=1))=(4,0) := by decide
example : (table (propagationTerm 1 2 (0:Fin 1) (.h 0))).length=4 := by decide

def yesCircuit : QmaHistoryCircuit where
  qubits:=1
  gates:=[]
  legal:=by decide
  initZeroWires:=∅
  outputWire:=0

def noCircuit : QmaHistoryCircuit where
  qubits:=1
  gates:=[]
  legal:=by decide
  initZeroWires:={0}
  outputWire:=0

theorem yes_witness : ∃φ : QState (Reg yesCircuit.qubits),
    QmaInitLegal yesCircuit φ ∧ Normalized φ ∧ 1 ≤ qmaHistoryAcceptProb yesCircuit φ := by
  refine ⟨Qatlib.Foundations.PureStateMath.Ket (fun _ => true),?_,normalized_ket _,?_⟩
  · intro p _ j hj
    exact (Finset.notMem_empty j hj).elim
  · have hm:=measureProb_smul_ket (c:=(1:ℂ)) (by norm_num)
      (fun _ : Fin 1 => true) (Finset.univ.filter (fun z : Reg 1 => z 0))
    have he : qmaHistoryAcceptProb yesCircuit (Qatlib.Foundations.PureStateMath.Ket (fun _ => true))=1 := by
      change MeasureProb (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 1 => true))
        (Finset.univ.filter (fun z : Reg 1 => z 0)) = 1
      simpa using hm
    exact he.ge

theorem no_sound : ∀φ : QState (Reg noCircuit.qubits),
    QmaInitLegal noCircuit φ → Normalized φ → qmaHistoryAcceptProb noCircuit φ ≤ 0 := by
  intro φ hL _
  change ∀p : Reg 1,φ p≠0 → ∀j∈({0}:Finset (Fin 1)),p j=false at hL
  have hz : ∀z : Reg 1,z 0=true → φ z=0 := by
    intro z hz
    by_contra hn
    have hh:=hL z hn 0 (by simp)
    simp [hz] at hh
  simp only [qmaHistoryAcceptProb,noCircuit,finiteCodeCircuit,List.map_nil,Qatlib.Foundations.QueryWordCore.Circuit.Run]
  unfold MeasureProb
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro z hz'
  have hb : z 0=true:=(Finset.mem_filter.mp hz').2
  simp [BornProb,hz z hb]

theorem actual_yes_physical :
    ∃η : QState (Phys (paid64 yesCircuit)),Normalized η ∧
      energy (fullHamiltonian (paid64 yesCircuit)) η ≤ yesCut (paid64 yesCircuit) := by
  exact (padded_full_contract yesCircuit 1 0 (by norm_num) (by simp; positivity)).1 yes_witness

theorem actual_no_physical (η : QState (Phys (paid64 noCircuit))) (hη : Normalized η) :
    noCut (paid64 noCircuit) ≤ energy (fullHamiltonian (paid64 noCircuit)) η := by
  exact (padded_full_contract noCircuit 1 0 (by norm_num) (by simp; positivity)).2.1 no_sound η hη

example : (paid64 yesCircuit).gates.length=64:=by rw [paid64_length]; rfl
example : (outputTerms 1 2 [.h 0] ∅ 0).length=3:=by rw [outputTerms_length]; decide

theorem actual_yes_encoded :
    ∃η : QState (Reg ((paid64 yesCircuit).gates.length+1)),Normalized η ∧
      energy (lhHamiltonian (normalizedEncoding (paid64 yesCircuit))) η ≤
        yesThreshold (paid64 yesCircuit) := by
  exact (padded_normalized_contract yesCircuit 1 0 (by norm_num) (by simp; positivity)).1 yes_witness

theorem actual_no_encoded (η : QState (Reg ((paid64 noCircuit).gates.length+1)))
    (hη : Normalized η) : noThreshold (paid64 noCircuit) ≤
      energy (lhHamiltonian (normalizedEncoding (paid64 noCircuit))) η := by
  exact (padded_normalized_contract noCircuit 1 0 (by norm_num) (by simp; positivity)).2.1 no_sound η hη

example (C : QmaHistoryCircuit) : lhLocal 5 (normalizedEncoding C) ∧
    lhHermitian (normalizedEncoding C) ∧ ∀t∈(normalizedEncoding C).terms,
      ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (lhEmbedTerm (normalizedEncoding C).width t)‖ ≤ 1 :=
  normalizedEncoding_schema C

end
end Tests.QmaPhysicalClockRegression
