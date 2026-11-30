/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Tactic.NormNum.NatLog
public import Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.WeightedReciprocalError

@[expose] public section

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Strict consumers for the pseudoinverse error, normalized scale, and precision of the same actual word

No upper bounds are taken as input; only genuine nonzero singular-value gaps
are provided. In the actual two-node PauliX example the blocks 0/1 include a
rank-deficient branch, the pseudoinverse target with weights 1/(-i) is -i,
and for the same word with b=2 the normalized scale is 4, the error 0, with
3 queries / 16 macro gates. The rank-deficient target does not claim to be a
true inverse; `IsUnit` serves only as an additional mathematical hypothesis.
The explicit integer cutoff and the general precision contract are checked
separately; the scalar cutoff check is not passed off as numerical execution
on a large workspace.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace QatlibTests.WeightedReciprocalRegression
open Matrix Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram
open scoped BigOperators Matrix.Norms.L2Operator

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (b : ℕ) (hb : 0 < b)
    (F : Matrix H I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (G₁ G₂ G₃ : J → Matrix H H ℂ)
    (h₁ : ∀ j, G₁ j ∈ unitaryGroup H ℂ) (h₂ : ∀ j, G₂ j ∈ unitaryGroup H ℂ)
    (h₃ : ∀ j, G₃ j ∈ unitaryGroup H ℂ) (U : Matrix H H ℂ)
    (hU : U ∈ unitaryGroup H ℂ) (d : J → ℂ) (j₀ : J) (hm : 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
    (δ : J → ℝ) (hd : ∀ j, 0 < δ j) (hd1 : ∀ j, δ j ≤ 1)
    (hg : ∀ j (i : Fin (Fintype.card I)),
      0 < Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j) i →
        δ j ≤ Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j) i) :
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := J) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle b U)
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginalWord b hb F G₁ G₂ G₃ d j₀
    O ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.BlockEncoding.BlockEncoding (∑ j, d j • Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb F))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb F)) ((b : ℝ) * Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
      (∑ j, ‖d j‖ * ((1 - (δ j)^2)^b / δ j)) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginal_pseudoinverse_encoding b hb F hF G₁ G₂ G₃ h₁ h₂ h₃ U hU d j₀ hm δ hd hd1 hg

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (K k : ℕ) (hK : 2 ≤ K)
    (F : Matrix H I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (G₁ G₂ G₃ : J → Matrix H H ℂ)
    (h₁ : ∀ j, G₁ j ∈ unitaryGroup H ℂ) (h₂ : ∀ j, G₂ j ∈ unitaryGroup H ℂ)
    (h₃ : ∀ j, G₃ j ∈ unitaryGroup H ℂ) (U : Matrix H H ℂ)
    (hU : U ∈ unitaryGroup H ℂ) (d : J → ℂ) (j₀ : J) (hm : 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
    (hg : ∀ j (i : Fin (Fintype.card I)),
      0 < Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j) i →
        (K : ℝ)⁻¹ ≤ Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j) i) :
    let b := K*K*(k + Nat.clog 2 K + 2)
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := J) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle b U)
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginalWord b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff_pos hK k) F G₁ G₂ G₃ d j₀
    O ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.BlockEncoding.BlockEncoding (∑ j, d j • Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff_pos hK k) F))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff_pos hK k) F))
      ((b : ℝ) * Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d) (Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d * ((2 : ℝ)⁻¹)^(k+2)) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginal_precision K k hK F hF G₁ G₂ G₃ h₁ h₂ h₃ U hU d j₀ hm hg

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (b : ℕ) (hb : 0 < b)
    (F : Matrix H I ℂ) (hF : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry F) (G₁ G₂ G₃ : J → Matrix H H ℂ)
    (h₁ : ∀ j, G₁ j ∈ unitaryGroup H ℂ) (h₂ : ∀ j, G₂ j ∈ unitaryGroup H ℂ)
    (h₃ : ∀ j, G₃ j ∈ unitaryGroup H ℂ) (U : Matrix H H ℂ)
    (hU : U ∈ unitaryGroup H ℂ) (d : J → ℂ) (j₀ : J) (hm : 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
    (δ : J → ℝ) (hd : ∀ j, 0 < δ j) (hd1 : ∀ j, δ j ≤ 1)
    (hg : ∀ j (i : Fin (Fintype.card I)),
      0 < Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j) i →
        δ j ≤ Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j) i)
    (hinv : ∀ j, IsUnit (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j)) :
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := J) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle b U)
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginalWord b hb F G₁ G₂ G₃ d j₀
    O ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.BlockEncoding.BlockEncoding (∑ j, d j • Ring.inverse (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F G₁ G₂ G₃ U j))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb F))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb F)) ((b : ℝ) * Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
      (∑ j, ‖d j‖ * ((1 - (δ j)^2)^b / δ j)) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginal_inverse_encoding b hb F hF G₁ G₂ G₃ h₁ h₂ h₃ U hU d j₀ hm δ hd hd1 hg hinv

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
    Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F (fun _ => 1) (fun _ => 1) G Qatlib.Foundations.PureStateMath.PauliX j = if j then 1 else 0 := by
  ext i k
  cases j <;> simp [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock, Qatlib.Concepts.Execution.WorkspaceCP.compress, F, Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.familyBodyMatrix, G, Qatlib.Foundations.PureStateMath.PauliX, Qatlib.Foundations.PureStateMath.permMatrix,
    Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The exact `one_singular` invariant under the original hypotheses and resource conventions. -/
private theorem one_singular (i : Fin (Fintype.card Unit)) :
    Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (1 : Matrix Unit Unit ℂ) i = 1 := by
  have h := Qatlib.Concepts.RandCompile.ChannelBudget.norm_apply_rightSingularBasis (1 : Matrix Unit Unit ℂ) i
  simpa only [Matrix.toLpLin_one, LinearMap.id_apply, OrthonormalBasis.norm_eq_one] using h.symm

/-- The exact `gap` invariant under the original hypotheses and resource conventions. -/
private theorem gap (j : Bool) (i : Fin (Fintype.card Unit))
    (hi : 0 < Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F (fun _ => 1) (fun _ => 1) G Qatlib.Foundations.PureStateMath.PauliX j) i) :
    (1 : ℝ) ≤ Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F (fun _ => 1) (fun _ => 1) G Qatlib.Foundations.PureStateMath.PauliX j) i := by
  rw [node_block] at hi ⊢
  cases j
  · have hz := Qatlib.Concepts.WalkSearch.Spectral.matrixSingularValues_le_spectralNorm (0 : Matrix Unit Unit ℂ) i
    simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
    simp only [norm_zero] at hz
    linarith
  · simp only [↓reduceIte]
    exact (one_singular i).ge

/-- The exact `target` invariant under the original hypotheses and resource conventions. -/
private theorem target :
    (∑ j : Bool, weights j • Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse
      (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.actualNodeBlock F (fun _ => 1) (fun _ => 1) G Qatlib.Foundations.PureStateMath.PauliX j)) =
      (-Complex.I) • (1 : Matrix Unit Unit ℂ) := by
  simp_rw [node_block]
  have h1 : Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (1 : Matrix Unit Unit ℂ) = 1 := by
    rw [Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse_of_isometry (by change (1 : Matrix Unit Unit ℂ)ᴴ * 1 = 1; simp)]
    simp
  simp [weights, Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse_zero, h1]

example :
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := Bool) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle 2 Qatlib.Foundations.PureStateMath.PauliX)
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginalWord 2 (by decide) F (fun _ : Bool => 1) (fun _ => 1) G weights false
    Qatlib.Concepts.BlockEncoding.BlockEncoding ((-Complex.I) • (1 : Matrix Unit Unit ℂ)) (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W)
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) F))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) F)) 4 0 ∧
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 3 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 16 := by
  have h := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.weightedOriginal_pseudoinverse_encoding 2 (by decide) F hF
    (fun _ : Bool => 1) (fun _ => 1) G
    (fun _ => (unitaryGroup Bool ℂ).one_mem) (fun _ => (unitaryGroup Bool ℂ).one_mem)
    hG Qatlib.Foundations.PureStateMath.PauliX Qatlib.Foundations.PureStateMath.pauliX_unitary weights false (by rw [mass]; norm_num)
    (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl) gap
  dsimp only at h
  rw [target, mass] at h
  norm_num [Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalError] at h
  refine ⟨?_, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  simpa only [neg_smul] using h.2.2.1

example (S : Matrix Unit Unit ℂ) (hS : IsUnit S) :
    Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse S = Ring.inverse S := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.pseudoinverse_eq_ringInverse S hS
example : ¬ IsUnit (0 : Matrix Unit Unit ℂ) := not_isUnit_zero
example : Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff 2 0 = 12 := by norm_num [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff]
example : 2 * Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff 2 0 - 1 = 23 ∧ 8 * Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff 2 0 = 96 := by
  norm_num [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff]

end QatlibTests.WeightedReciprocalRegression
