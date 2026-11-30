/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitImpl.GateSynthesis.GateCountsDefs
public import Qatlib.Concepts.CircuitImpl.GateSynthesis.GatesDefs
public import Qatlib.Concepts.AmplitudeSearch.Amplification.ExecutionDefs
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.CircuitImpl.GateSynthesis.GateCounts
public import Qatlib.Concepts.CircuitImpl.GateSynthesis.ImplementationEffective
public import Qatlib.Concepts.CircuitImpl.GateSynthesis.Gates

@[expose] public section

open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CircuitImpl.GateSynthesis
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QmaCompleteness.WitnessSampler Qatlib.Concepts.QmaCompleteness.WitnessSampler.SeparatingQMAFromQCMAWithAClassicalOracle2025 Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.ResourceBounds.AsymBounds
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.AmplitudeSearch.Amplification.GateSynthesis

/-! Strict consumers of the Part 1 gates construction package:

* The Section 8 tight count ledger: the two-level programme
  of the frozen Section 8 construction against the dimension count a generic
  unitary is forced to spend, the `4^n` parameter count of the unitary group
  that supplies the source's threshold constant, the `Theta(n^3 4^n)` primitive
  bill, and the Haar-null transport of the reachable family.
* The dynamic live-wire semantics: the quantum state
  evolution of a dynamic programme, which the frozen syntactic ledger does not
  check, together with the peak workspace of a workspace allocation.

These are the strict consumers of the package. -/

set_option autoImplicit false
namespace QatlibTests.BarencoSharpCompletionRegression

open Matrix
open scoped ENNReal

/-! ## The Section 8 tight count ledger -/

/-- The Section 8 two-level programme is calibrated against the dimension
count: its count is `Theta(4^n)` and it exceeds Reck's count by exactly the
Hilbert-space dimension `2^n`; the `4^n` threshold constant is the real
parameter count of the unitary group on `n` wires. -/
example (n : ℕ) (hn : 1 ≤ n) :
    4 ^ n ≤ 4 * Qatlib.Concepts.CircuitImpl.GateSynthesis.reckTwoLevelLower n ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.reckTwoLevelLower n ≤ Qatlib.Concepts.CircuitImpl.GateSynthesis.section8TwoLevelCount n ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.section8TwoLevelCount n ≤ 4 ^ n ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.unitaryParamCount (2 ^ n) = 4 ^ n ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.suParamCount (2 ^ n) = 4 ^ n - 1 :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause14_section8_count_ledger n hn

/-- The primitive bill of the frozen Section 8 programme is
`Theta(n^3 4^n)`. -/
example (n : ℕ) (hn : 1 ≤ n) :
    12 * 4 ^ n * n ^ 3 ≤ Qatlib.Concepts.CircuitImpl.GateSynthesis.section8PrimitiveBudget n ∧
    Qatlib.Concepts.CircuitImpl.GateSynthesis.section8PrimitiveBudget n ≤ 7498 * 4 ^ n * n ^ 3 :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause14_primitive_budget_bounds n hn

/-- The source's Section 8 threshold is the statement that the reachable
family's parameter count is below the unitary group's parameter count. -/
example (n r : ℕ) :
    9 * r + 3 * n + 1 < 4 ^ n ↔ 9 * r + 3 * n + 1 < Qatlib.Concepts.CircuitImpl.GateSynthesis.unitaryParamCount (2 ^ n) :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause14_threshold_equals_chart n r

/-- The Haar-null transport: a reachable family below the real dimension of
the ambient operator space has a dense complement. -/
example {n : ℕ} (wires : List (Fin n × Fin n))
    (hlen : 15 * wires.length + 3 * n + 1 < 2 * 4 ^ n) :
    Dense (Set.range (kakCircuitFullFn wires)).compl :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause14_reachable_complement_dense wires hlen

/-- The Section 8 unreachable-operator statement for the actual unitary
target family. -/
example {n : ℕ} (wires : List (Fin n × Fin n))
    (hdim : ((4 ^ n : ℕ) : ℝ≥0∞) ≤ dimH (Qatlib.Concepts.CircuitImpl.GateSynthesis.unitaryTarget (n := n)))
    (hlen : 15 * wires.length + 3 * n + 1 < 4 ^ n) :
    ∃ V, V ∈ Qatlib.Concepts.CircuitImpl.GateSynthesis.unitaryTarget (n := n) ∧ V ∉ Set.range (kakCircuitFullFn wires) :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause14_unitary_target_outside wires hdim hlen

/-! ## The dynamic live-wire semantics -/

/-- The quantum execution of a dynamic programme agrees with its live-wire
execution on computational-basis states: the frozen syntactic ledger does not
check this. -/
example {N : ℕ} (base : ℕ) (ops : List DynOp) (x : Reg N)
    (hclassical : Qatlib.Concepts.CircuitImpl.GateSynthesis.classicalWord N (opsGates ops)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Reg N) (Reg N) ℂ) (finiteCodeCircuit N (opsGates ops)) (Ket x) =
      Ket (Qatlib.Concepts.CircuitImpl.GateSynthesis.liveRun base ops ⟨x, List.range base⟩).bits :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.walkGoal_live_wire_quantum_semantics base ops x (List.range base) hclassical

/-- The peak workspace of a single workspace allocation is exactly one wire. -/
example {N : ℕ} {base w : ℕ} (hbase : base ≤ w) (x : Reg N) :
    Qatlib.Concepts.CircuitImpl.GateSynthesis.livePeakWorkspace base [DynOp.alloc w] ⟨x, List.range base⟩ = 1 :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.clause11_alloc_peak_workspace hbase x

end QatlibTests.BarencoSharpCompletionRegression

/-! ## The strict consumer of the next gate layer -/


/-- **The two-level count ledger of Section 8.** -/
theorem next_two_level_ledger (n : ℕ) (hn : 1 ≤ n) :
    4 ^ n ≤ 4 * Qatlib.Concepts.CircuitImpl.GateSynthesis.reckTwoLevelLower n ∧
      Qatlib.Concepts.CircuitImpl.GateSynthesis.reckTwoLevelLower n ≤ Qatlib.Concepts.CircuitImpl.GateSynthesis.section8TwoLevelCount n ∧
      Qatlib.Concepts.CircuitImpl.GateSynthesis.section8TwoLevelCount n ≤ 4 ^ n :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.two_level_count_ledger n hn

/-- **The primitive budget ledger of Section 8.** -/
theorem next_primitive_ledger (n : ℕ) (hn : 1 ≤ n) :
    12 * 4 ^ n * n ^ 3 ≤ Qatlib.Concepts.CircuitImpl.GateSynthesis.section8PrimitiveBudget n ∧
      Qatlib.Concepts.CircuitImpl.GateSynthesis.section8PrimitiveBudget n ≤ 7498 * 4 ^ n * n ^ 3 :=
  Qatlib.Concepts.CircuitImpl.GateSynthesis.primitive_budget_ledger n hn

/-- **The instruction, two-level and primitive budgets of the unit.** -/
theorem next_gate_ledger (n : ℕ) :
    Qatlib.Concepts.CircuitImpl.GateSynthesis.instructionBudget n = Qatlib.Concepts.CircuitImpl.GateSynthesis.section8InstructionCost n ∧
      Qatlib.Concepts.CircuitImpl.GateSynthesis.twoLevelCount n = Qatlib.Concepts.CircuitImpl.GateSynthesis.section8TwoLevelCount n ∧
      Qatlib.Concepts.CircuitImpl.GateSynthesis.primitiveBudget n = Qatlib.Concepts.CircuitImpl.GateSynthesis.section8PrimitiveBudget n :=
  ⟨Qatlib.Concepts.CircuitImpl.GateSynthesis.instruction_budget_eq n, Qatlib.Concepts.CircuitImpl.GateSynthesis.two_level_count_eq n, Qatlib.Concepts.CircuitImpl.GateSynthesis.primitive_budget_eq n⟩
