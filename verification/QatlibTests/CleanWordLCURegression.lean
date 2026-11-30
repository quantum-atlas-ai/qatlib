/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidSlot.CleanWordLCU

@[expose] public section

open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Strict consumers showing that a clean block suffices and a full-space SELECT is unnecessary

The actual oracle flips the tag whenever the dirty flag is `true`, so it is not
any full-space SELECT. The clean frame pins the flag to `false`, and the
compressed block is nevertheless the identity tag by tag. The input word has a
single `forward` and is independent of the unknown oracle; the cancellation
coefficients run through the same actual weighted word to give the zero-target
encoding, still paying one query and three known matrix macros. Neither the
oracle, PREPARE synthesis, nor retries are treated as free.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace QatlibTests.CleanWordLCURegression
open Matrix Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

example {J T I : Type} [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    (L : Matrix T I ℂ) (O : Matrix (J × T) (J × T) ℂ)
    (W : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (J × T))) (Y : J → Matrix I I ℂ)
    (d : J → ℂ) (j₀ : J) (hmass : 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d)
    (hL : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L) (hW : Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W ∈ unitaryGroup (J × T) ℂ)
    (hblock : Qatlib.Concepts.Execution.WorkspaceCP.compress ((1 : Matrix J J ℂ) ⊗ₖ L) (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W)
      ((1 : Matrix J J ℂ) ⊗ₖ L) = Qatlib.Concepts.BlockEncoding.LCU.select Y) :
    Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding (∑ j, (d j / (Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass d : ℂ)) • Y j)
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord d j₀ W)) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ L) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j₀ L) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord d j₀ W) = Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord d j₀ W) = Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W + 3 ∧
    (Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W → Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord d j₀ W)) :=
  Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.clean_word_lcu_encoding_cost L O W Y d j₀ hmass hL hW hblock

private def flip (p : Bool × Bool) : Bool × Bool := (p.1 ^^ p.2, p.2)
/-- The exact `flip_involutive` invariant under the original hypotheses and resource conventions. -/
private theorem flip_involutive : Function.Involutive flip := by
  intro p
  rcases p with ⟨j,h⟩
  cases j <;> cases h <;> rfl

private def O : Matrix (Bool × Bool) (Bool × Bool) ℂ := Qatlib.Foundations.PureStateMath.permMatrix flip
private def L : Matrix Bool Unit ℂ := fun h _ => if h = false then 1 else 0
private def raw : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (Bool × Bool)) := [.forward]
private def weights (j : Bool) : ℂ := if j then -1 else 1

/-- The exact `O_unitary` invariant under the original hypotheses and resource conventions. -/
private theorem O_unitary : O ∈ unitaryGroup (Bool × Bool) ℂ :=
  Qatlib.Foundations.PureStateMath.permMatrix_unitary flip_involutive

/-- The exact `L_isometry` invariant under the original hypotheses and resource conventions. -/
private theorem L_isometry : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L := by
  ext i j
  simp [L, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The exact `clean_block` invariant under the original hypotheses and resource conventions. -/
private theorem clean_block :
    Qatlib.Concepts.Execution.WorkspaceCP.compress ((1 : Matrix Bool Bool ℂ) ⊗ₖ L) O
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ L) = Qatlib.Concepts.BlockEncoding.LCU.select (fun _ : Bool => (1 : Matrix Unit Unit ℂ)) := by
  ext ⟨j,i⟩ ⟨k,l⟩
  cases j <;> cases k <;>
    simp [Qatlib.Concepts.Execution.WorkspaceCP.compress, Matrix.mul_apply, Matrix.conjTranspose_apply, L, O, Qatlib.Foundations.PureStateMath.permMatrix,
      flip, Qatlib.Concepts.BlockEncoding.LCU.select, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]

-- This matrix cannot satisfy the stronger hdiag required by the older interface.
example : ¬ ∃ V : Bool → Matrix Bool Bool ℂ, O = Qatlib.Concepts.BlockEncoding.LCU.select V := by
  rintro ⟨V,h⟩
  have he := congrArg (fun M => M (true,true) (false,true)) h
  norm_num [O, Qatlib.Foundations.PureStateMath.permMatrix, flip, Qatlib.Concepts.BlockEncoding.LCU.select] at he

/-- The exact `mass` invariant under the original hypotheses and resource conventions. -/
private theorem mass : Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass weights = 2 := by
  norm_num [Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass, weights, Fintype.sum_bool]

/-- The exact `weighted_target` invariant under the original hypotheses and resource conventions. -/
private theorem weighted_target :
    (∑ j : Bool, (weights j / (Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass weights : ℂ)) • (1 : Matrix Unit Unit ℂ)) = 0 := by
  rw [mass]
  ext i j
  norm_num [Fintype.sum_bool, weights]

-- Output, cost and legality refer to this one emitted word, not separate programs.
example :
    Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding (0 : Matrix Unit Unit ℂ)
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord weights false raw)) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false L) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame false L) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord weights false raw) = 1 ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord weights false raw) = 3 ∧
    Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord weights false raw) := by
  have he : Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O raw = O := by simp [raw, Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate, Qatlib.Concepts.CoherentSim.CoherentOAA.instructionMatrix]
  have h := Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.clean_word_lcu_encoding_cost L O raw (fun _ : Bool => (1 : Matrix Unit Unit ℂ))
    weights false (by rw [mass]; norm_num) L_isometry (by rw [he]; exact O_unitary)
    (by rw [he]; exact clean_block)
  rw [weighted_target] at h
  refine ⟨h.1, ?_, ?_, h.2.2.2 (by simp [raw])⟩
  · simpa [raw, Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount] using h.2.1
  · simpa [raw, Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount] using h.2.2.1

example : Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.CoherentSim.CoherentOAA.adjointCircuit (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord weights false raw)) = 1 := by
  rw [Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount_adjointCircuit]
  simp [Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord, Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotBody, Qatlib.Concepts.LcuPostselect.ScaledLCU.scaledLCUAdjointWord,
    Qatlib.Concepts.QsvtCore.QueryLowerBound.substituteAdjointCircuit, raw, Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount]

example : ¬ 0 < Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass (fun _ : Bool => (0 : ℂ)) := by
  simp [Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass]

end QatlibTests.CleanWordLCURegression
