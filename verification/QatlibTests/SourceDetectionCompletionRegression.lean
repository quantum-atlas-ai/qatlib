/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution
public import Qatlib.Concepts.QuantumGibbs.FormAlgebra.Detection

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.QuantumGibbs.FormAlgebra Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GraphEnergy.ZeroEnergy
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.BusySpectrum
open Qatlib.Concepts.WalkSearch.ProjectorCS
open Qatlib.Concepts.WalkSearch.TauEmbedding
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.WalkSearch.Detection
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.WalkSearch.TwoLevelLower

/-! Strict consumer of the general-graph source detection execution.

The consumer below is *not* a `#check` of unproved propositions: it builds a
concrete non-uniform three-vertex rational kernel, executes the actual setup
and check words on it, and consumes the proved output law, the certified
error bound and the paid ledgers of those words.

The second part of this module is the strict anchor of the construction: it
consumes the source-detection endpoints of
`Qatlib.Concepts.QuantumGibbs.FormAlgebra.Detection` on concrete
instances, with the empty marked set, the output events and the measured
costs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QuantumAlgorithm
namespace QatlibTests.SourceDetectionCompletionRegression

open Matrix
open scoped Classical BigOperators

/-- A concrete **non-uniform** rational stochastic kernel on three vertices:
the row of `none` is `(1/2, 1/3, 1/6)` and the other rows differ from it, so
the kernel is neither matching nor regular. -/
def threeVertexWeight (v u : Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralVertex 2) : ℚ :=
  if v = none then
    (if u = none then (1 : ℚ) / 2 else if u = some 0 then (1 : ℚ) / 3 else (1 : ℚ) / 6)
  else if v = some 0 then
    (if u = none then (1 : ℚ) / 4 else if u = some 0 then (1 : ℚ) / 4 else (1 : ℚ) / 2)
  else
    (if u = none then (1 : ℚ) / 3 else if u = some 0 then (1 : ℚ) / 3 else (1 : ℚ) / 3)

/-- The concrete three-vertex kernel used by the consumer. -/
def threeVertexKernel : Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralKernel 2 where
  weight := threeVertexWeight
  nonnegative := by
    intro v u
    unfold threeVertexWeight
    split_ifs <;> simp_all
  rowSum := by
    intro v
    simp only [Fintype.sum_option, Fin.sum_univ_two]
    unfold threeVertexWeight
    split_ifs <;> simp_all
    all_goals norm_num

/-- The marked part used by the consumer: the two vertices `some 0` and
`some 1`. -/
def threeVertexMarked : Finset (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.GeneralVertex 2) := {some 0, some 1}

/-- The consumer of the general source detection execution: the *actual* words
are legal, the executed detector reproduces the marked part of the row, and
the paid ledgers are charged on those very words. -/
theorem source_detection_consumer :
    WellFormedAdjointCircuit (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord threeVertexKernel none 3) ∧
    WellFormedAdjointCircuit (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalCheckWord threeVertexMarked) ∧
    adjointQueryCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord threeVertexKernel none 3) = 0 ∧
    adjointGateCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord threeVertexKernel none 3) = 2 ∧
    rationalWeightComparisons (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.rowWeight threeVertexKernel none) 3 = 2 * 2 * 3 ∧
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalMarkedMass threeVertexMarked
        (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalDetectionExecution threeVertexKernel none threeVertexMarked)
      = ∑ u ∈ threeVertexMarked, (threeVertexWeight none u : ℝ) := by
  refine ⟨Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.generalSetupWord_wellFormed threeVertexKernel none 3,
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalCheckWord_wellFormed threeVertexMarked, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hQ, hG, hC⟩ := Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.generalSetupWord_costs threeVertexKernel none 3
    exact hQ
  · obtain ⟨hQ, hG, hC⟩ := Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.generalSetupWord_costs threeVertexKernel none 3
    exact hG
  · obtain ⟨hQ, hG, hC⟩ := Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.generalSetupWord_costs threeVertexKernel none 3
    exact hC
  · exact Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalDetectionExecution_exact threeVertexKernel none threeVertexMarked

/-- The consumer of the certified error bound: the marked amplitudes of the
numerical execution differ from the exact ones by at most the setup error. -/
theorem source_detection_error_consumer :
    (∑ u ∈ threeVertexMarked, ‖((evaluate 1 (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalSetupWord threeVertexKernel none 3)
        *ᵥ Ket none) u - (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalRowState threeVertexKernel none) u)‖ ^ 2)
      ≤ (32 * (2 : ℝ) / 2 ^ 3) ^ 2 :=
  Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalDetectionExecution_amplitude_error threeVertexKernel none threeVertexMarked 3

/-- The consumer of the precision index: the *paid ledger* of the setup word
really changes with the precision, so the precision is not a decorative
index. -/
theorem source_detection_precision_consumer :
    rationalWeightComparisons (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.rowWeight threeVertexKernel none) 3 = 12 ∧
      rationalWeightComparisons (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.rowWeight threeVertexKernel none) 5 = 20 := by
  obtain ⟨hQ, hG, hC⟩ := Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.generalSetupWord_costs threeVertexKernel none 3
  obtain ⟨hQ', hG', hC'⟩ := Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccess.generalSetupWord_costs threeVertexKernel none 5
  exact ⟨hC, hC'⟩

/-- The consumer of the check word: the marked reflection is a legal one-gate
word with no oracle query, and it preserves the marked mass. -/
theorem source_detection_check_consumer :
    adjointQueryCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalCheckWord threeVertexMarked) = 0 ∧
    adjointGateCount (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalCheckWord threeVertexMarked) = 1 ∧
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalMarkedMass threeVertexMarked
        (Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalMarkedReflection threeVertexMarked
          *ᵥ (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalRowState threeVertexKernel none))
      = Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalMarkedMass threeVertexMarked (Qatlib.Concepts.QuantumGibbs.FormAlgebra.GeneralWalkAccessDefs.generalRowState threeVertexKernel none) := by
  exact ⟨Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalCheckWord_costs threeVertexMarked |>.1,
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalCheckWord_costs threeVertexMarked |>.2,
    Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecution.generalMarkedMass_check threeVertexMarked _⟩

/-! ## The source-detection construction endpoints

The consumers below exercise the source-detection endpoints: the paid counts
of the *actual* detection program on a concrete chain, the marked mass of the
detection state, the unitarity of the source marker, the concrete `δ`-gap
family, the real find endpoint, the Johnson relation carrier, the fair-bit
uniform source and the `λ = 1` branch of the Theorem-5 endpoint law. -/

section TwoVertexDetection

open _root_

/-- A concrete two-vertex stochastic kernel: every entry is `1/2`, so the rows
sum to one and the kernel is a transition matrix. -/
noncomputable def detUniformTwo : Fin 2 → Fin 2 → ℝ := fun _ _ => (1 : ℝ) / 2

/-- The concrete two-vertex kernel is a transition matrix. -/
theorem detUniformTwo_transition : Qatlib.Concepts.WalkSearch.TwoLevelLower.IsTransitionMatrix detUniformTwo := by
  refine ⟨?_, ?_⟩
  · intro x y
    norm_num [detUniformTwo]
  · intro x
    simp [detUniformTwo]

/-- The `clause5Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause5Spec := Qatlib.Concepts.QuantumGibbs.FormAlgebra.sourceDetection_clause5_endpoint

/-- The `clause6Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause6Spec := Qatlib.Concepts.QuantumGibbs.FormAlgebra.sourceDetection_clause6_endpoint

/-- The `clause7Spec` endpoint is inhabited. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause7Spec := Qatlib.Concepts.QuantumGibbs.FormAlgebra.sourceDetection_clause7_endpoint

/-- The source-detection account on a concrete two-vertex chain: the *actual*
detection program is charged `4 K + 1` row directions, `4 K + 1` marker calls
and `4 K + 2` known macros, the detection state carries exactly the marked
fraction of the marked mass, and the source marker is a unitary of
the doubled chain space. -/
example (S : Finset (Fin 2)) (j : Fin 2) (K : ℕ) :
    detectionCounts (detectionProgram j K) = (4 * K + 1, 4 * K + 1, 4 * K + 2) ∧
      MeasureProb (detectionInitial detUniformTwo) {xy | xy.1 ∈ S} = markedFraction S ∧
      Qatlib.Concepts.QuantumGibbs.FormAlgebra.DetectionExecutionDefs.generalMarkedReflection ({xy : Fin 2 × Fin 2 | xy.1 ∈ S} : Finset (Fin 2 × Fin 2))
        ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  obtain ⟨hc, hm, hu⟩ := dev_source_detection_account detUniformTwo S j K detUniformTwo_transition
  exact ⟨hc, hm, hu⟩

/-- The measured cost consumer, read off the actual detection word: at run
length `K = 3` the detection program really costs `13` row directions, `13`
marker calls and `14` macros. -/
example : detectionCounts (detectionProgram (0 : Fin 2) 3) = (13, 13, 14) := by
  have h := detectionProgram_actual_counts (0 : Fin 2) 3
  norm_num at h ⊢
  exact h

/-- The empty marked set of the source-detection account: the detection state
of an unmarked chain carries no marked mass at all. -/
example : MeasureProb (detectionInitial detUniformTwo)
      {xy : Fin 2 × Fin 2 | xy.1 ∈ (∅ : Finset (Fin 2))} = 0 := by
  have h := (dev_source_detection_account detUniformTwo (∅ : Finset (Fin 2)) (0 : Fin 2) 0
    detUniformTwo_transition).2
  simp [markedFraction] at h
  exact h

/-- The concrete `δ`-gap family: the complete
graph on four vertices carries a symmetric-chain gap of at least `1`. -/
example : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    SymmetricChainGap (regularKernel (completeGraph 4) ((4 : ℝ) - 1)) δ :=
  _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.complete_graph_symmetric_chain_gap 4 (by norm_num)

/-- The real find endpoint: the marked-output mass
of the actual find run decomposes into the per-element output masses, and the
run is one-sided at the empty marked set. -/
example (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : QState (Fin 2 × Fin 2)) :
    _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindSuccessMass W ψ ({0} : Finset (Fin 2)) 1 1 1
      = ∑ x ∈ ({0} : Finset (Fin 2)),
          _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindElementMass W ψ ({0} : Finset (Fin 2)) 1 1 1 x
      ∧ _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.devFindSuccessMass W ψ (∅ : Finset (Fin 2)) 1 1 1 = 0 := by
  have h := _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.dev_find_endpoint W ψ ({0} : Finset (Fin 2)) 1 1 1
  have h0 := _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.dev_find_endpoint W ψ (∅ : Finset (Fin 2)) 1 1 1
  exact ⟨h.1, h0.2.2 rfl⟩

/-- The Johnson relation carrier: the Johnson
kernel is symmetric and non-negative on a ground set of four elements. -/
example : ∀ (s t : _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.JohnsonVertex (Fin 4) 2),
    _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 s t
      = _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 t s
      ∧ 0 ≤ _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.WalkSearchDefs.johnsonKernel (Fin 4) 2 s t := by
  intro s t
  exact ⟨_root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.johnsonKernel_symm 2 s t,
    _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.johnsonKernel_nonneg 2 (by norm_num) (by norm_num) s t⟩

/-- The fair-bit uniform source: at the least
width that carries three run lengths, every run length has exactly one accepted
record and the acceptance rate is at least one half. -/
example : ∃ (b : ℕ) (draw : Reg b → Option (Fin 3)),
    3 ≤ 2 ^ b ∧
      (∀ K K' : Fin 3,
        (∑ r : Reg b, if draw r = some K then (1 : ℝ) else 0) =
          (∑ r : Reg b, if draw r = some K' then (1 : ℝ) else 0)) ∧
      (2 * (∑ K : Fin 3, ∑ r : Reg b, if draw r = some K then (1 : ℝ) else 0)
          ≥ (2 ^ b : ℝ)) :=
  _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.dev_uniform_source 3 (by norm_num)

/-- The `λ = 1` branch of the Theorem-5 endpoint law: on the `+1` eigenspace
of the bipartite discriminant both signed `τ`-maps vanish, for the concrete
identity frames. -/
example : ∀ u : QState (Fin 2 ⊕ Fin 2),
    bipartiteDiscriminant (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u
      = ((1 : ℝ) : ℂ) • u →
      ∀ s : Bool,
        bipartiteTauLinear (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 s u = 0 :=
  _root_.Qatlib.Concepts.QuantumGibbs.FormAlgebra.bipartite_tau_endpoint_vanishes_dev
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry]) (by simp [Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry])

/-- The residual lists are non-empty: they name the open obligations of the
three endpoints. -/
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause5Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause5Residual]
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause6Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause6Residual]
example : Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause7Residual ≠ [] := by simp [Qatlib.Concepts.QuantumGibbs.FormAlgebra.clause7Residual]

end TwoVertexDetection

end QatlibTests.SourceDetectionCompletionRegression
end QuantumAlgorithm
