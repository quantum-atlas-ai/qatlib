/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.DualityDefs
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.DualityBounds

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MatrixAccess.FrameFilterUse
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QsVtStability Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge

/-!
# Strict regression: finite data-frame preparation, CPP numerical margins, and the caller's own frames/workspace

This file is a strict consumer of the finite-data-frame construction:

1. `coordinate_frame_preparation`: the same finite data-frame input → an actual reflection-gate
   preparation program → a normalized state → a numerical margin, and consumes the
   CPP call types, ledgers, and numerical margins;
2. `coordinate_frame_filtered_program`: the genuine filtered product on the caller's own left/right frames
   and flag workspace, the exact corner-block identity, the fixed gate set and query
   ledger, and — on the same integer-bit backend execution — the number of bits read,
   the paid access, and the numerical error of the run;
3. `empty_word_filtered_program`: the degenerate branch — with a zero-column (empty) data body,
   the filtered program consists of the single filter macro gate and zero queries, and
   the integer-bit backend ledger still gives the bits read and the numerical error of
   the run;
4. `noncoordinate_frame_differs_from_corner`: the flag-false sector block of the actual filtered
   product is **not** the bare `corner(U·V)` (on a non-coordinate frame the filtered
   corner is `1/2` while the unfiltered corner is `1`).
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithm
namespace FiniteFrameFilteredWalkRegression

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

/-- The single-point full-amplitude state is normalized. -/
theorem normalizedOne : Normalized (fun _ : Fin 1 => (1 : ℂ)) := by
  unfold Normalized
  simp

/-! ## A concrete instance of a finite data frame -/

/-- The coordinate address embedding on `Reg 1`. -/
def coordEmbed1 : Fin 1 ↪ Reg 1 :=
  ⟨fun _ => fun _ => false, fun a b _ => Subsingleton.elim a b⟩

/-- Exact rational data for the coordinate frame: every matrix entry is rational,
and the error bound is a nonzero thousandth. -/
def coordFrameData : Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.FiniteFrameData 1 1 where
  bits := 10
  entries := fun j x =>
    { re := if x = coordEmbed1 j then 1 else 0, im := 0 }
  entryError := 1 / 1000
  entryError_nonneg := by
    have h : (0 : ℝ) ≤ (1 : ℝ) / 1000 := by positivity
    exact h

/-- The frame realized by this finite data is exactly the coordinate frame. -/
theorem coordFrameData_realize :
    coordFrameData.realize = coordinateKnownFrame 1 1 coordEmbed1 := by
  ext x j
  by_cases h : x = coordEmbed1 j
  · simp [coordFrameData, coordinateKnownFrame, Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.FiniteFrameData.realize,
      Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.FiniteComplex.toComplex, h]
  · simp [coordFrameData, coordinateKnownFrame, Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.FiniteFrameData.realize,
      Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.FiniteComplex.toComplex, h]

/-- Entrywise fidelity between the finite data and the coordinate frame: the realized
values equal the exact values, so the error bound holds. -/
theorem coordFrameData_fidelity :
    Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.FrameDataFidelity coordFrameData (coordinateKnownFrame 1 1 coordEmbed1) := by
  refine ⟨?_⟩
  intro x j
  rw [coordFrameData_realize]
  simp [coordinateKnownFrame, coordFrameData]

/-! ## The actual preparation program and the numerical margin -/

/-- **The preparation consumer.** The same finite-data input yields an actual
reflection-gate preparation program, a normalized state, and a controlled numerical
margin, together with CPP call types and ledgers independent of the frame numerics. -/
theorem coordinate_frame_preparation :
    (∃ gs : List (ReflectionGate (1 + (1 + 1))), reflectionLegal gs ∧
        gs.length ≤ 128 * (1 + 1) ^ 2 * 4 ^ 1 ∧
        Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (reflectionCompile gs) (knownFrameEmbed 1 (Ket (fun _ => false))) =
          knownFrameEmbed 1 (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFramePrepared coordFrameData (fun _ => 1))) ∧
      Normalized (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFramePrepared coordFrameData (fun _ => 1)) ∧
      ‖stateVector (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFramePrepared coordFrameData (fun _ => 1))
          - stateVector (coordinateKnownFrame 1 1 coordEmbed1 *ᵥ (fun _ => 1))‖
        ≤ 2 * Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameOpError coordFrameData
          * ‖stateVector (coordFrameData.realize *ᵥ (fun _ => 1))‖⁻¹ ∧
      1 - Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameOpError coordFrameData
        ≤ ‖stateVector (coordFrameData.realize *ᵥ (fun _ => 1))‖ ∧
      ‖Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameProjector coordFrameData
          - rangeProjector (coordinateKnownFrame 1 1 coordEmbed1)‖
        ≤ Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameProjectorError coordFrameData ∧
      (∀ z : ℂ, IsPhase z →
        ‖phaseRotation (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameProjector coordFrameData) z
            - phaseRotation (rangeProjector (coordinateKnownFrame 1 1 coordEmbed1)) z‖
          ≤ 2 * Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameProjectorError coordFrameData) ∧
      (∀ fs : List (Fin 1 → ℝ), cppCounts (cppCompile fs) =
        (fs.length, 2 * (fs.length / 2), 2 * ((fs.length + 1) / 2), fs.length)) := by
  obtain ⟨hprog, hnorm, herr, hlow, hproj, hphase, hcpp⟩ :=
    Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.clause11_endpoint (F := coordinateKnownFrame 1 1 coordEmbed1)
      (coordinateKnownFrame_isometry 1 1 coordEmbed1) coordFrameData_fidelity
      normalizedOne (by
        have h : Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameOpError coordFrameData = 2 / 1000 := by
          simp [Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameOpError, coordFrameData]
          norm_num
        rw [h]
        norm_num)
  exact ⟨hprog, hnorm, herr, hlow, hproj, hphase, hcpp⟩

/-! ## The caller's own frames, workspace, and integer-bit backend -/

/-- **The caller-side consumer.** The caller runs the genuine filtered program on its
own flag workspace; its flag-false sector block is `V · rangeProjector F · U`; the
corner-block identity holds; the fixed gate set and query ledger are exact; and the
integer-bit backend ledger gives the bits read, the paid access, and the numerical
error of the run. -/
theorem coordinate_frame_filtered_program :
    evaluate (parallelOracle (J := Bool) (1 : Matrix (Reg 1) (Reg 1) ℂ))
        (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredProgram (coordinateKnownFrame 1 1 coordEmbed1)
          [.forward] [.forward])
      = frameFilteredProduct (coordinateKnownFrame 1 1 coordEmbed1)
        (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward])
        (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward]) ∧
      (∀ x y, frameFilteredProduct (coordinateKnownFrame 1 1 coordEmbed1)
          (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward])
          (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward]) (false, x) (false, y)
        = ((evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward])
            * rangeProjector (coordinateKnownFrame 1 1 coordEmbed1)
            * (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward])) x y) ∧
      compress (flagFrame (1 : Matrix (Reg 1) (Reg 1) ℂ))
          (frameFilteredProduct (coordinateKnownFrame 1 1 coordEmbed1)
            (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward])
            (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward]))
          (flagFrame (coordinateKnownFrame 1 1 coordEmbed1))
        = compress (1 : Matrix (Reg 1) (Reg 1) ℂ)
            (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward])
            (coordinateKnownFrame 1 1 coordEmbed1)
          * compress (coordinateKnownFrame 1 1 coordEmbed1)
            (evaluate (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward])
            (coordinateKnownFrame 1 1 coordEmbed1) ∧
      adjointQueryCount (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredProgram (coordinateKnownFrame 1 1 coordEmbed1)
          [.forward] [.forward]) = 1 + 1 ∧
      adjointGateCount (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredProgram (coordinateKnownFrame 1 1 coordEmbed1)
          [.forward] [.forward]) = 0 + 0 + 1 ∧
      ‖Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameProjector coordFrameData
          - rangeProjector (coordinateKnownFrame 1 1 coordEmbed1)‖
        ≤ Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameProjectorError coordFrameData ∧
      errOf (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredEvents coordFrameData [.forward] [.forward] (1 / 1000)) = 1 / 1000 ∧
      countEvent Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.isReadEvent
          (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredEvents coordFrameData [.forward] [.forward] (1 / 1000))
        = Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameBitCost coordFrameData := by
  obtain ⟨heval, hblock, hcorner, hq, hg, hproj, herr⟩ :=
    Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.clause12_endpoint (F := coordinateKnownFrame 1 1 coordEmbed1)
      (coordinateKnownFrame_isometry 1 1 coordEmbed1) coordFrameData_fidelity
      (1 : Matrix (Reg 1) (Reg 1) ℂ) (coordinateKnownFrame 1 1 coordEmbed1)
      (1 : Matrix (Reg 1) (Reg 1) ℂ) [.forward] [.forward]
  exact ⟨heval, hblock, hcorner, hq, hg, hproj, (herr (1 / 1000)).1,
    (herr (1 / 1000)).2⟩

/-- **The degenerate caller-side consumer.** When the data body is empty, the filtered
program consists of the single filter macro gate with zero queries, and the integer-bit
backend ledger still gives the bits read and the numerical error of the run. -/
theorem empty_word_filtered_program :
    adjointQueryCount (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredProgram (coordinateKnownFrame 1 1 coordEmbed1) [] [])
        = 0 + 0 ∧
      adjointGateCount (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredProgram (coordinateKnownFrame 1 1 coordEmbed1) [] [])
        = 0 + 0 + 1 ∧
      errOf (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredEvents coordFrameData [] [] (1 / 1000)) = 1 / 1000 ∧
      countEvent Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.isReadEvent (Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.callerFilteredEvents coordFrameData [] [] (1 / 1000))
        = Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.finiteFrameBitCost coordFrameData := by
  obtain ⟨_, _, _, hq, hg, _, herr⟩ :=
    Qatlib.Concepts.AdversaryBounds.AdvDuality.ConstructionStageA.WalkSpectral4.clause12_endpoint (F := coordinateKnownFrame 1 1 coordEmbed1)
      (coordinateKnownFrame_isometry 1 1 coordEmbed1) coordFrameData_fidelity
      (1 : Matrix (Reg 1) (Reg 1) ℂ) (coordinateKnownFrame 1 1 coordEmbed1)
      (1 : Matrix (Reg 1) (Reg 1) ℂ) [] []
  exact ⟨hq, hg, (herr (1 / 1000)).1, (herr (1 / 1000)).2⟩

/-- **The non-corner-block consumer.** On the non-coordinate frame `|+⟩` the corner
block of the actual filtered product is `1/2`, while the unfiltered bare corner block
is `1` — the actual filtered product cannot be replaced by `corner(U·V)`. -/
theorem noncoordinate_frame_differs_from_corner :
    compress zeroFrameCol (1 : Matrix Bool Bool ℂ) zeroFrameCol = 1 ∧
      compress (flagFrame zeroFrameCol) (frameFilteredProduct plusFrameCol 1 1)
          (flagFrame zeroFrameCol) = (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      MeasureProb (ApplyGate (frameFilteredProduct plusFrameCol 1 1) (Ket (false, false)))
        {(false, false)} = 1 / 4 :=
  frame_filter_noncoordinate_actual_leakage_consumer

end FiniteFrameFilteredWalkRegression
end QuantumAlgorithm
