/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidSlot.NativeWeightedLCUSlot
public import Qatlib.Concepts.NonNormalSpec.ResolventWord.NeumannProgram.NativeNeumannLogCutoff
public import Qatlib.Papers.InfiniteQSP26.MainResults
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Weighted LCU Slots and Reciprocal Tails

Consumes three operator-level statements: the exponentially decaying reciprocal-approximation tail at logarithmic depth, a Lipschitz bound on the QSP bridge operator under coefficient perturbation, and the weighted LCU slot whose encoding adds three gates and no extra queries.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.FiniteBitCost Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
namespace QatlibTests.OperatorConsumerRegression
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
example (K k : ℕ) (hK : 2≤K) :
    Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalError (K:ℝ)⁻¹ (K*K*(k+Nat.clog 2 K+2))≤((2:ℝ)⁻¹)^(k+2) :=
  Qatlib.Concepts.NonNormalSpec.ResolventWord.LogarithmicReciprocalTail.logarithmic_reciprocal_tail K k hK
example : Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalError (2:ℝ)⁻¹ 12≤(1/4:ℝ) := by
  have h := Qatlib.Concepts.NonNormalSpec.ResolventWord.LogarithmicReciprocalTail.logarithmic_reciprocal_tail 2 0 (by decide)
  norm_num [Nat.clog] at h ⊢
  exact h

open Qatlib.Concepts.LaurentPolys.FiniteBitCost in
example (psi chi : ℕ → ℝ) (d : ℕ) (x delta : ℝ) (hx : 0≤x) (hx1 : x≤1)
    (hd : 0≤delta) (he : ∀ k≤d,|psi k-chi k|≤delta) :
    ‖Qatlib.Concepts.LaurentPolys.FiniteBitCost.rhwQSPBridgeOperator psi x d-Qatlib.Concepts.LaurentPolys.FiniteBitCost.rhwQSPBridgeOperator chi x d‖≤((2*d+1:ℕ):ℝ)*delta :=
  Qatlib.Papers.InfiniteQSP26.MainResults.rhw_qsp_bridge_qsp_difference psi chi d x delta hx hx1 hd he

example {J H I : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] (j0 : J) (A : J → Matrix I I ℂ) (U : J → Matrix H H ℂ)
    (F : Matrix H I ℂ) (c : J → ℂ) (alpha eps : J → ℝ)
    (O : Matrix (J×H) (J×H) ℂ) (W : List (Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep (J×H)))
    (he : ∀ j,Qatlib.Concepts.BlockEncoding.BlockEncoding (A j) (U j) F F (alpha j) (eps j))
    (hm : 0<Qatlib.Concepts.BlockEncoding.EncodingCore.coefficientMass (Qatlib.Concepts.LcuPostselect.ScaledLCU.scaledLCUCoefficients c alpha))
    (hdiag : Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O W=Qatlib.Concepts.BlockEncoding.LCU.select U) (hw : Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit W) :
    Qatlib.Concepts.BlockEncoding.BlockEncoding (∑j,c j • A j)
      (Qatlib.Concepts.CoherentSim.CoherentOAA.evaluate O (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord (Qatlib.Concepts.LcuPostselect.ScaledLCU.scaledLCUCoefficients c alpha) j0 W))
      (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j0 F) (Qatlib.Concepts.LcuPostselect.ScaledLCU.tagFrame j0 F) (∑j,‖c j‖*alpha j) (∑j,‖c j‖*eps j) ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord (Qatlib.Concepts.LcuPostselect.ScaledLCU.scaledLCUCoefficients c alpha) j0 W)=
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount W ∧
    Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlotWord (Qatlib.Concepts.LcuPostselect.ScaledLCU.scaledLCUCoefficients c alpha) j0 W)=
      Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount W+3 := by
  have h := Qatlib.Concepts.LcuPostselect.ScaledLCU.PaidWeightedLCUSlot.weightedLCUSlot_encoding_cost j0 A U F c alpha eps O W he hm hdiag hw
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
end QatlibTests.OperatorConsumerRegression
