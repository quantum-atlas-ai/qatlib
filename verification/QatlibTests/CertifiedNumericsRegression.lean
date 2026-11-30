/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibTests.FinitePrecisionNativeRegression
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.Numerics

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! v3 construction entry for Foundations-NUMERICS.
The complete model, statements, proofs and actual consumers are pending.
Import wiring is not mathematical completion evidence. -/
set_option autoImplicit false

/-! ## The strict consumer of the next numerics layer -/


/-- **The approximation polynomial is the frozen one.** -/
theorem next_approximation_frozen (n : ℕ) : cheb n = Qatlib.Concepts.OrderedOracle.TiSdpBridge.chebT n :=
  approximation_is_frozen n

/-- **The degree of the approximation polynomial is the requested degree.** -/
theorem next_approximation_degree (n : ℕ) : (cheb n).natDegree = n :=
  approximation_degree n

/-- **The endpoint values of the approximation polynomial.** -/
theorem next_approximation_endpoints (n : ℕ) :
    (cheb n).eval 1 = 1 ∧ (cheb n).eval (-1) = (-1 : ℝ) ^ n :=
  ⟨approximation_right_endpoint n, approximation_left_endpoint n⟩

/-- **The arithmetic ledger of a numerical budget.** -/
theorem next_numerical_ledger (b : NumericalBudget) :
    numericalBitCost b = b.degree * b.nodes ∧
      numericalCoefficientCount b = b.degree + 1 :=
  ⟨numerical_bit_cost b, numerical_coefficient_count b⟩
