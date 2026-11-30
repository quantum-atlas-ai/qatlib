/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.ShiftedOriginalWord

@[expose] public section

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Strict consumers for the actual shifted blocks on the original common frame

A complete restatement of the controlled-U coordinate transport, the corner
blocks that carry the original exact encoding to the actual (zI-A)/B, and the
error/cost of the same emitted word. No free shifted oracle or free
controlled-U is assumed. The actual eight-slot padding cancels in the sum but
still contributes to the mass; concretely, with A=U=F=1, α=1, B=2, the nodes
z=0/1 yield -1/2 and 0 respectively. The pole branch only provides a
pseudoinverse and does not claim to be a true inverse.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
-- Matches the source interface: the standard nested product instance term has size 148, without replacing its decision algorithm.
set_option synthInstance.maxSize 256
noncomputable section
namespace QatlibTests.ShiftedOriginalRegression
open Matrix Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts
open scoped BigOperators Matrix.Norms.L2Operator

example {H : Type} [Fintype H] [DecidableEq H] (U : Matrix H H ℂ) :
    Qatlib.Foundations.PureStateMath.BornBridge.relabelGate (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotWireEquiv H) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotOracle U) =
      Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := Fin 4) (Qatlib.Concepts.LocalMachine.LocalTransport.controlOracle U) := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotOracle_relabel U

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (F : Matrix H I ℂ) (A : Matrix I I ℂ)
    (U : Matrix H H ℂ) (α B : ℝ) (z : J → ℂ) (j : J)
    (hbe : Qatlib.Concepts.BlockEncoding.BlockEncoding A U F F α 0) (hB : 0 < B) (hbound : ∀ j, α + ‖z j‖ ≤ B) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)
      (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.nodeLeft α B z j * Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.nodePhase α B z j * Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotOracle U * Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.nodePrepare α B z j)
      (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F) = ((B⁻¹ : ℝ) : ℂ) • (z j • (1 : Matrix I I ℂ) - A) :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.actualNodeBlock_eq_shift F A U α B z hbe hB hbound j

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (b : ℕ) (hb : 0 < b)
    (F : Matrix H I ℂ) (A : Matrix I I ℂ) (U : Matrix H H ℂ) (α B : ℝ) (z : J → ℂ)
    (hbe : Qatlib.Concepts.BlockEncoding.BlockEncoding A U F F α 0) (hB : 0 < B) (hbound : ∀ j, α + ‖z j‖ ≤ B)
    (d : J → ℂ) (j₀ : J) (hm : 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
    (δ : J → ℝ) (hd : ∀ j, 0 < δ j) (hd1 : ∀ j, δ j ≤ 1)
    (hg : ∀ j (i : Fin (Fintype.card I)), 0 < Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift A (z j) B) i →
      δ j ≤ Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift A (z j) B) i) :
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := J) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotOracle U))
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeightedWord b hb F α B z d j₀
    O ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.BlockEncoding.BlockEncoding (∑ j, d j • Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse
      (((B⁻¹ : ℝ) : ℂ) • (z j • (1 : Matrix I I ℂ) - A)))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      ((b : ℝ) * Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d) (∑ j, ‖d j‖ * Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalError (δ j) b) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeighted_encoding_error b hb F A U α B z hbe hB hbound d j₀ hm δ hd hd1 hg

example : Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftCoefficient 0 1 2 (false,1) = (1/2 : ℂ) ∧
    Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftCoefficient 0 1 2 (false,2) = -(1/2 : ℂ) ∧
    Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftCoefficient 0 1 2) = 2 := by
  norm_num [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftCoefficient, Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftSlack, Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass, Fintype.sum_prod_type,
    Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

private def z (j : Bool) : ℂ := if j then 1 else 0
private def weights (j : Bool) : ℂ := if j then -Complex.I else 1
/-- The exact `hbe` invariant under the original hypotheses and resource conventions. -/
private theorem hbe : Qatlib.Concepts.BlockEncoding.BlockEncoding (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ)
    (1 : Matrix Unit Unit ℂ) (1 : Matrix Unit Unit ℂ) 1 0 := by
  refine ⟨(unitaryGroup Unit ℂ).one_mem, ?_, ?_, by norm_num, le_rfl, ?_⟩
  · change (1 : Matrix Unit Unit ℂ)ᴴ * 1 = 1; simp
  · change (1 : Matrix Unit Unit ℂ)ᴴ * 1 = 1; simp
  · simp [Qatlib.Concepts.Execution.WorkspaceCP.compress]
/-- The exact `bound` invariant under the original hypotheses and resource conventions. -/
private theorem bound (j : Bool) : (1 : ℝ) + ‖z j‖ ≤ 2 := by
  cases j <;> norm_num [z]
/-- The exact `mass` invariant under the original hypotheses and resource conventions. -/
private theorem mass : Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass weights = 2 := by
  norm_num [Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass, weights, Fintype.sum_bool]
/-- The exact `normalized_case` invariant under the original hypotheses and resource conventions. -/
private theorem normalized_case (j : Bool) :
    Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift (1 : Matrix Unit Unit ℂ) (z j) 2 =
      if j then 0 else (-1/2 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  ext i k
  cases j <;> norm_num [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift, z]

/-- The exact `scalar_singular` invariant under the original hypotheses and resource conventions. -/
private theorem scalar_singular (c : ℂ) (i : Fin (Fintype.card Unit)) :
    Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (c • (1 : Matrix Unit Unit ℂ)) i = ‖c‖ := by
  have h := Qatlib.Concepts.RandCompile.ChannelBudget.norm_apply_rightSingularBasis (c • (1 : Matrix Unit Unit ℂ)) i
  simpa only [map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
    norm_smul, OrthonormalBasis.norm_eq_one, mul_one] using h.symm

/-- The exact `gap` invariant under the original hypotheses and resource conventions. -/
private theorem gap (j : Bool) (i : Fin (Fintype.card Unit))
    (hi : 0 < Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift (1 : Matrix Unit Unit ℂ) (z j) 2) i) :
    (1/2 : ℝ) ≤ Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift (1 : Matrix Unit Unit ℂ) (z j) 2) i := by
  rw [normalized_case] at hi ⊢
  cases j
  · simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢
    rw [scalar_singular]
    norm_num
  · simp only [↓reduceIte] at hi ⊢
    have hz := Qatlib.Concepts.WalkSearch.Spectral.matrixSingularValues_le_spectralNorm (0 : Matrix Unit Unit ℂ) i
    simp only [norm_zero] at hz
    linarith

/-- The exact `pinv_half` invariant under the original hypotheses and resource conventions. -/
private theorem pinv_half : Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse ((-1/2 : ℂ) • (1 : Matrix Unit Unit ℂ)) =
    (-2 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  have hab : ((-1/2 : ℂ) • (1 : Matrix Unit Unit ℂ)) * ((-2 : ℂ) • 1) = 1 := by
    ext i j; norm_num [Matrix.mul_apply]
  have hba : ((-2 : ℂ) • (1 : Matrix Unit Unit ℂ)) * ((-1/2 : ℂ) • 1) = 1 := by
    ext i j; norm_num [Matrix.mul_apply]
  apply Eq.symm
  apply Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse_unique
  · rw [hab, Matrix.one_mul]
  · rw [hba, Matrix.one_mul]
  · rw [hab, Matrix.conjTranspose_one]
  · rw [hba, Matrix.conjTranspose_one]

/-- The exact `target` invariant under the original hypotheses and resource conventions. -/
private theorem target :
    (∑ j : Bool, weights j • Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift (1 : Matrix Unit Unit ℂ) (z j) 2)) =
      (-2 : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  simp_rw [normalized_case]
  simp [weights, Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse_zero, pinv_half]

example :
    let F := (1 : Matrix Unit Unit ℂ)
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := Bool) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle 2 (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotOracle (1 : Matrix Unit Unit ℂ)))
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeightedWord 2 (by decide) F 1 2 z weights false
    Qatlib.Concepts.BlockEncoding.BlockEncoding ((-2 : ℂ) • (1 : Matrix Unit Unit ℂ)) (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W)
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F))) 4 (9/4) ∧
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 3 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 16 := by
  have h := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeighted_encoding_error 2 (by decide) (1 : Matrix Unit Unit ℂ) 1 1 1 2 z hbe
    (by norm_num) bound weights false (by rw [mass]; norm_num)
    (fun _ => 1/2) (fun _ => by norm_num) (fun _ => by norm_num) gap
  dsimp only at h
  rw [target, mass] at h
  norm_num [Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalError, weights] at h
  refine ⟨?_, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  simpa only [neg_smul] using h.2.2.1

example : Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift (1 : Matrix Unit Unit ℂ) 1 2 = 0 := by simp [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift]
example : ¬ IsUnit (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift (1 : Matrix Unit Unit ℂ) 1 2) := by
  simp [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift]

end QatlibTests.ShiftedOriginalRegression
