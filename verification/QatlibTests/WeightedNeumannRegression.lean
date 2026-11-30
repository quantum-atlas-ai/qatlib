/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.WeightedOriginalOracle

@[expose] public section

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Strict consumers for the same actual weighted Neumann word

A complete restatement of the weighted finite target, the original oracle,
known-gate legality, and the cost of the same word. The two nodes share the
same PauliX and a clean frame: the actual blocks 0/1 carry complex
coefficients 1/(-i), and for b=2 the output is exactly -i/4, still with
3 queries / 16 known-matrix macro gates. The true inverse word is checked
separately for the same counts and the adjoint evaluation. No correct final
clean block or whole-space SELECT is assumed as input, and native
synthesis/retry is not certified.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace QatlibTests.WeightedNeumannRegression
open Matrix Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (b : ℕ) (hb : 0 < b)
    (F : Matrix H I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (G₁ G₂ G₃ : J → Matrix H H ℂ)
    (h₁ : ∀ j, G₁ j ∈ unitaryGroup H ℂ) (h₂ : ∀ j, G₂ j ∈ unitaryGroup H ℂ)
    (h₃ : ∀ j, G₃ j ∈ unitaryGroup H ℂ) (U : Matrix H H ℂ)
    (hU : U ∈ unitaryGroup H ℂ) (d : J → ℂ) (j₀ : J) (hm : 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d) :
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := J) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle b U)
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginalWord b hb F G₁ G₂ G₃ d j₀
    O ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
      (∑ j, (d j / (Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d : ℂ)) • (((b : ℂ)⁻¹) •
        ((Qatlib.Concepts.Execution.WorkspaceCP.compress F (G₁ j * G₂ j * U * G₃ j) F)ᴴ *
          ∑ k ∈ Finset.range b,
            (1 - Qatlib.Concepts.Execution.WorkspaceCP.compress F (G₁ j * G₂ j * U * G₃ j) F *
              (Qatlib.Concepts.Execution.WorkspaceCP.compress F (G₁ j * G₂ j * U * G₃ j) F)ᴴ)^k)))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb F))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb F)) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginal_encoding_cost b hb F hF G₁ G₂ G₃ h₁ h₂ h₃ U hU d j₀ hm

private def F : Matrix Bool Unit ℂ := fun h _ => if h = false then 1 else 0
private def G : Bool → Matrix Bool Bool ℂ := fun j => if j then Qatlib.Foundations.PureStateMath.PauliX else 1
private def weights (j : Bool) : ℂ := if j then -Complex.I else 1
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
/-- The exact `mass` invariant under the original hypotheses and resource conventions. -/
private theorem mass : Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass weights = 2 := by
  norm_num [Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass, weights, Fintype.sum_bool]
/-- The exact `node_block` invariant under the original hypotheses and resource conventions. -/
private theorem node_block (j : Bool) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress F (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.familyBodyMatrix (fun _ => 1) (fun _ => 1) G Qatlib.Foundations.PureStateMath.PauliX j) F =
      if j then 1 else 0 := by
  ext i k
  cases j <;> simp [Qatlib.Concepts.Execution.WorkspaceCP.compress, F, Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.familyBodyMatrix, G, Qatlib.Foundations.PureStateMath.PauliX, Qatlib.Foundations.PureStateMath.permMatrix,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The exact `weighted_target` invariant under the original hypotheses and resource conventions. -/
private theorem weighted_target :
    (∑ j : Bool, (weights j / (Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass weights : ℂ)) •
      (((2 : ℂ)⁻¹) • Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann
        (Qatlib.Concepts.Execution.WorkspaceCP.compress F (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.familyBodyMatrix (fun _ => 1) (fun _ => 1) G Qatlib.Foundations.PureStateMath.PauliX j) F) 2)) =
      (-Complex.I / 4) • (1 : Matrix Unit Unit ℂ) := by
  rw [mass]
  simp_rw [node_block]
  ext i j
  norm_num [Fintype.sum_bool, weights, Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.leftDefectNeumann, Finset.sum_range_succ]
  ring

private def word : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Bool × Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.NeumannBranchSpace 1 (Fin 2 × Bool))) :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginalWord 2 (by decide) F (fun _ : Bool => 1) (fun _ => 1) G weights false
private def oracle : Matrix (Bool × Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.NeumannBranchSpace 1 (Fin 2 × Bool))
    (Bool × Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.NeumannBranchSpace 1 (Fin 2 × Bool)) ℂ :=
  Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := Bool) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle 2 Qatlib.Foundations.PureStateMath.PauliX)

example :
    Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding ((-Complex.I / 4) • (1 : Matrix Unit Unit ℂ))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate oracle word) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) F))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) F)) ∧
    oracle ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit word ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount word = 3 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount word = 16 := by
  have h := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginal_encoding_cost 2 (by decide) F hF (fun _ : Bool => 1) (fun _ => 1) G
    (fun _ => (unitaryGroup Bool ℂ).one_mem) (fun _ => (unitaryGroup Bool ℂ).one_mem)
    hG Qatlib.Foundations.PureStateMath.PauliX Qatlib.Foundations.PureStateMath.pauliX_unitary weights false (by rw [mass]; norm_num)
  dsimp only at h
  norm_num only at h
  have ht := weighted_target
  norm_num only at ht
  rw [ht] at h
  exact ⟨h.2.2.1, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

example : Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate oracle (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit word) = (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate oracle word)ᴴ ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit word) = 3 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit word) = 16 := by
  have h := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginal_encoding_cost 2 (by decide) F hF (fun _ : Bool => 1) (fun _ => 1) G
    (fun _ => (unitaryGroup Bool ℂ).one_mem) (fun _ => (unitaryGroup Bool ℂ).one_mem)
    hG Qatlib.Foundations.PureStateMath.PauliX Qatlib.Foundations.PureStateMath.pauliX_unitary weights false (by rw [mass]; norm_num)
  refine ⟨Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate_adjointCircuit _ _, ?_, ?_⟩
  · exact (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount_adjointCircuit _).trans h.2.2.2.1
  · exact (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount_adjointCircuit _).trans h.2.2.2.2

example : ¬ 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass (fun _ : Bool => (0 : ℂ)) := by
  simp [Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass]

end QatlibTests.WeightedNeumannRegression
