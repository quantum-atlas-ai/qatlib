/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.ShiftedResolvent

@[expose] public section

open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Strict consumers for the original target at B scale: mass, error, and accounting of the same word

An independent restatement of the pseudoinverse of the original (zI-A), the
true inverse when `IsUnit` holds, and the public precision contract, with both
the normalized scale and the error retaining the /B factor. Concretely, with
A=U=F=1, B=2, z=0/1, the original target is -1 rather than the normalized
block pseudoinverse -2; for the same word with b=2 the scale is 2, the error
9/8, with 3 queries / 16 macro gates. The pole still fails to be `IsUnit`.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 256
noncomputable section
namespace QatlibTests.ShiftedResolventRegression
open Matrix Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts
open scoped BigOperators Matrix.Norms.L2Operator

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
    Qatlib.Concepts.BlockEncoding.BlockEncoding (∑ j, d j • Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (z j • (1 : Matrix I I ℂ) - A))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (((b : ℝ)/B) * Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d) ((∑ j, ‖d j‖ * ((1 - (δ j)^2)^b / δ j)) / B) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeighted_unscaled_error b hb F A U α B z hbe hB hbound d j₀ hm δ hd hd1 hg

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (b : ℕ) (hb : 0 < b)
    (F : Matrix H I ℂ) (A : Matrix I I ℂ) (U : Matrix H H ℂ) (α B : ℝ) (z : J → ℂ)
    (hbe : Qatlib.Concepts.BlockEncoding.BlockEncoding A U F F α 0) (hB : 0 < B) (hbound : ∀ j, α + ‖z j‖ ≤ B)
    (d : J → ℂ) (j₀ : J) (hm : 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
    (δ : J → ℝ) (hd : ∀ j, 0 < δ j) (hd1 : ∀ j, δ j ≤ 1)
    (hg : ∀ j (i : Fin (Fintype.card I)), 0 < Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift A (z j) B) i →
      δ j ≤ Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift A (z j) B) i)
    (hinv : ∀ j, IsUnit (z j • (1 : Matrix I I ℂ) - A)) :
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := J) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotOracle U))
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeightedWord b hb F α B z d j₀
    O ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.BlockEncoding.BlockEncoding (∑ j, d j • Ring.inverse (z j • (1 : Matrix I I ℂ) - A))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b hb (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (((b : ℝ)/B) * Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d) ((∑ j, ‖d j‖ * Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalError (δ j) b) / B) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeighted_inverse_error b hb F A U α B z hbe hB hbound d j₀ hm δ hd hd1 hg hinv

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (K k : ℕ) (hK : 2 ≤ K)
    (F : Matrix H I ℂ) (A : Matrix I I ℂ) (U : Matrix H H ℂ) (α B : ℝ) (z : J → ℂ)
    (hbe : Qatlib.Concepts.BlockEncoding.BlockEncoding A U F F α 0) (hB : 0 < B) (hbound : ∀ j, α + ‖z j‖ ≤ B)
    (d : J → ℂ) (j₀ : J) (hm : 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
    (hg : ∀ j (i : Fin (Fintype.card I)), 0 < Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift A (z j) B) i →
      (K : ℝ)⁻¹ ≤ Qatlib.Concepts.RandCompile.ChannelBudget.matrixSingularValues (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.normalizedShift A (z j) B) i) :
    let b := K*K*(k + Nat.clog 2 K + 2)
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := J) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotOracle U))
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeightedWord b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff_pos hK k) F α B z d j₀
    O ∈ unitaryGroup _ ℂ ∧ Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧
    Qatlib.Concepts.BlockEncoding.BlockEncoding (∑ j, d j • Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (z j • (1 : Matrix I I ℂ) - A))
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff_pos hK k) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame b (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.precisionCutoff_pos hK k) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (((b : ℝ)/B) * Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d) (Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d * ((2 : ℝ)⁻¹)^(k+2) / B) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 2*b-1 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 8*b :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeighted_unscaled_precision K k hK F A U α B z hbe hB hbound d j₀ hm hg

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
private theorem bound (j : Bool) : (1 : ℝ) + ‖z j‖ ≤ 2 := by cases j <;> norm_num [z]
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

/-- The exact `target` invariant under the original hypotheses and resource conventions. -/
private theorem target :
    (∑ j : Bool, weights j • Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.unscaledShift (1 : Matrix Unit Unit ℂ) (z j))) =
      (-1 : Matrix Unit Unit ℂ) := by
  have hc (j : Bool) : Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.unscaledShift (1 : Matrix Unit Unit ℂ) (z j) =
      if j then 0 else (-1 : Matrix Unit Unit ℂ) := by
    cases j <;> simp [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.unscaledShift, z]
  have hpi : Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (-1 : Matrix Unit Unit ℂ) = -1 := by
    have hi : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (-1 : Matrix Unit Unit ℂ) := by change (-1 : Matrix Unit Unit ℂ)ᴴ * (-1) = 1; simp
    rw [Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse_of_isometry hi]
    simp
  simp_rw [hc]
  simp [weights, Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse_zero, hpi]

example :
    let F := (1 : Matrix Unit Unit ℂ)
    let O := Qatlib.Concepts.CopyEvolution.Discriminate.parallelOracle (J := Bool) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannOracle 2 (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.slotOracle (1 : Matrix Unit Unit ℂ)))
    let W := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeightedWord 2 (by decide) F 1 2 z weights false
    Qatlib.Concepts.BlockEncoding.BlockEncoding (-1 : Matrix Unit Unit ℂ) (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W)
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F)))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.uniformNeumannFrame 2 (by decide) (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftFrame F))) 2 (9/8) ∧
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W = 3 ∧ Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W = 16 := by
  have h := Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.shiftedWeighted_unscaled_error 2 (by decide) (1 : Matrix Unit Unit ℂ) 1 1 1 2 z hbe
    (by norm_num) bound weights false (by rw [mass]; norm_num)
    (fun _ => 1/2) (fun _ => by norm_num) (fun _ => by norm_num) gap
  dsimp only at h
  rw [target, mass] at h
  norm_num [Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalError, weights] at h
  exact ⟨h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

example : Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse (Complex.I • (1 : Matrix Unit Unit ℂ)) =
    (-Complex.I) • (1 : Matrix Unit Unit ℂ) := by
  rw [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.pseudoinverse_smul _ _ Complex.I_ne_zero,
    Qatlib.Concepts.CoherentSim.CoherentOAA.matrixPseudoinverse_of_isometry (by change (1 : Matrix Unit Unit ℂ)ᴴ * 1 = 1; simp)]
  simp
example : ¬ IsUnit (Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.unscaledShift (1 : Matrix Unit Unit ℂ) 1) := by simp [Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.Shifts.unscaledShift]

end QatlibTests.ShiftedResolventRegression
