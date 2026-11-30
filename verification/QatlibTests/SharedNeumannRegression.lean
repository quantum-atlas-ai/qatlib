/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.SharedOriginalOracle

@[expose] public section

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Strict consumers for the multi-node Neumann word over a single shared original oracle

The word's parameters are only the known gate list, the frame, and `b`; `U` is
not among the constructor arguments. The finite left-defect polynomial of the
target is restated independently, together with the original spectator oracle,
the legality of the known gates, and the exact cost accounting. The concrete
two-node example uses the same `PauliX`: the compression at node `false` is
`0`, and the compression at node `true` is `1`. For `b=2` the actual joint
target is diag(0,1/2) with queries/macro gates 3/13; for `b=1` it is 1/5.
Neither the per-node oracle, the correct final compression, nor the error
conclusion is placed into the input. Native gate synthesis is checked
separately.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace QatlibTests.SharedNeumannRegression
open Matrix Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (b : ℕ) (hb : 0 < b)
    (F : Matrix H I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (G₁ G₂ G₃ : J → Matrix H H ℂ)
    (h₁ : ∀ j, G₁ j ∈ unitaryGroup H ℂ) (h₂ : ∀ j, G₂ j ∈ unitaryGroup H ℂ)
    (h₃ : ∀ j, G₃ j ∈ unitaryGroup H ℂ) (U : Matrix H H ℂ)
    (hU : U ∈ unitaryGroup H ℂ) :
    let O := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle b (Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := J) U)
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.sharedOriginalWord b hb F G₁ G₂ G₃
    O ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
      (((b : ℂ)⁻¹) • Qatlib.Concepts.BlockEncoding.LCU.select (fun j =>
        (Qatlib.Concepts.Execution.WorkspaceCP.compress F (G₁ j * G₂ j * U * G₃ j) F)ᴴ *
          ∑ k ∈ Finset.range b,
            (1 - Qatlib.Concepts.Execution.WorkspaceCP.compress F (G₁ j * G₂ j * U * G₃ j) F *
              (Qatlib.Concepts.Execution.WorkspaceCP.compress F (G₁ j * G₂ j * U * G₃ j) F)ᴴ)^k))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.labelFrame (J := J) F))
      (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.labelFrame (J := J) F)) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b-3 :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.sharedOriginal_encoding_cost b hb F hF G₁ G₂ G₃ h₁ h₂ h₃ U hU

private def F : Matrix Bool Unit ℂ := fun h _ => if h = false then 1 else 0
private def G : Bool → Matrix Bool Bool ℂ := fun j => if j then Qatlib.Foundations.PureStateMath.PauliX else 1
/-- The exact `hF` invariant under the original hypotheses and resource conventions. -/
private theorem hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F := by
  ext i j
  simp [F, Matrix.mul_apply, Matrix.conjTranspose_apply]
/-- The exact `hG` invariant under the original hypotheses and resource conventions. -/
private theorem hG : ∀ j, G j ∈ unitaryGroup Bool ℂ := by
  intro j
  cases j
  · exact (unitaryGroup Bool ℂ).one_mem
  · exact Qatlib.Foundations.PureStateMath.pauliX_unitary

/-- The exact `node_block` invariant under the original hypotheses and resource conventions. -/
private theorem node_block (j : Bool) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress F (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.familyBodyMatrix (fun _ => 1) (fun _ => 1) G Qatlib.Foundations.PureStateMath.PauliX j) F =
      if j then 1 else 0 := by
  ext i k
  cases j <;> simp [Qatlib.Concepts.Execution.WorkspaceCP.compress, F, Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.familyBodyMatrix, G, Qatlib.Foundations.PureStateMath.PauliX, Qatlib.Foundations.PureStateMath.permMatrix,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The exact `node_target` invariant under the original hypotheses and resource conventions. -/
private theorem node_target :
    ((2 : ℂ)⁻¹) • Qatlib.Concepts.BlockEncoding.LCU.select (fun j : Bool => Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann
      (Qatlib.Concepts.Execution.WorkspaceCP.compress F (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.familyBodyMatrix (fun _ => 1) (fun _ => 1) G Qatlib.Foundations.PureStateMath.PauliX j) F) 2) =
      Qatlib.Concepts.BlockEncoding.LCU.select (fun j : Bool => if j then ((1/2 : ℂ) • (1 : Matrix Unit Unit ℂ)) else 0) := by
  simp_rw [node_block]
  ext ⟨j,i⟩ ⟨k,l⟩
  cases j <;> cases k <;> simp [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann, Qatlib.Concepts.BlockEncoding.LCU.select, Finset.sum_range_succ]

example :
    let O := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle 2 (Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := Bool) Qatlib.Foundations.PureStateMath.PauliX)
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.sharedOriginalWord 2 (by decide) F (fun _ : Bool => 1) (fun _ => 1) G
    Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
      (Qatlib.Concepts.BlockEncoding.LCU.select (fun j : Bool => if j then ((1/2 : ℂ) • (1 : Matrix Unit Unit ℂ)) else 0))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.labelFrame (J := Bool) F))
      (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.labelFrame (J := Bool) F)) ∧
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 3 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 13 := by
  have h := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.sharedOriginal_encoding_cost 2 (by decide) F hF (fun _ : Bool => 1) (fun _ => 1) G
    (fun _ => (unitaryGroup Bool ℂ).one_mem) (fun _ => (unitaryGroup Bool ℂ).one_mem)
    hG Qatlib.Foundations.PureStateMath.PauliX Qatlib.Foundations.PureStateMath.pauliX_unitary
  dsimp only at h
  norm_num only at h
  have hn := node_target
  norm_num only at hn
  rw [hn] at h
  exact ⟨h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

example : Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.sharedOriginalWord 1 (by decide) F
      (fun _ : Bool => 1) (fun _ => 1) G) = 1 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.sharedOriginalWord 1 (by decide) F
      (fun _ : Bool => 1) (fun _ => 1) G) = 5 := by
  have h := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.sharedOriginal_encoding_cost 1 (by decide) F hF (fun _ : Bool => 1) (fun _ => 1) G
    (fun _ => (unitaryGroup Bool ℂ).one_mem) (fun _ => (unitaryGroup Bool ℂ).one_mem)
    hG Qatlib.Foundations.PureStateMath.PauliX Qatlib.Foundations.PureStateMath.pauliX_unitary
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

-- A nonnormal block catches the adjoint and multiplication orientation.
example : Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann (!![0, (1/2 : ℂ); 0, 0]) 2 =
    !![0, 0; (7/8 : ℂ), 0] := by
  have hstar : starRingEnd ℂ (2 : ℂ) = 2 := star_ofNat 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann, Finset.sum_range_succ, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, hstar]

example : Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 = 0 := by
  simp [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann]

end QatlibTests.SharedNeumannRegression
