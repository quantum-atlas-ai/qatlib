/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Papers.MonteCarloInt20.MainResults.FiniteTermCode
public import Qatlib.Concepts.QueryComplexity.DegreeMethod.QuerySpace

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Papers.MonteCarloInt20.MainResults.TermCode
open Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.HspRecovery.CyclicRecovery
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QueryComplexity.AdversarySearch
open Qatlib.Concepts.SpectralReadout.PhaseReadout Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.StoppingCore.InterruptBridge
open Qatlib.Concepts.CompressedQuery.CompressOracle

/-! Strict consumer for the actual API.
There are instances for the fixed coherent input, the two reference values,
the fully compiled words, the actual costs, and the differing per-path query
counts.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Stage.QuerySpace.Regression

open Matrix
open scoped Classical BigOperators

/-- The two data points entangle the address, target, and workspace registers simultaneously, and the relative phase is not real. -/
def entangled : QState (Data Bool Bool) := fun q =>
  if q = ((true, false), true) then (3 / 5 : ℂ)
  else if q = ((false, true), false) then (4 / 5 : ℂ) * Complex.I
  else 0

theorem entangled_normalized : Normalized entangled := by
  unfold Normalized
  simp_rw [← Complex.normSq_eq_norm_sq]
  norm_num [entangled, Fintype.sum_prod_type, Complex.normSq_apply]

def oneQuery : Circuit (Data Bool Bool) := [.query]
def twoQueries : Circuit (Data Bool Bool) := [.query, .query]

/-- The same source applies to all unknown f in the known zero-reference class. -/
example (f : Bool → Bool) (hf : f false = false) :
    Run (bareOracle f) (Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit false oneQuery) (referenceInput false entangled) =
      referenceInput false (Run (workspaceBitOracle f) oneQuery entangled) :=
  Qatlib.Concepts.QueryComplexity.DegreeMethod.run_compileCircuit false f false hf oneQuery entangled

/-- The fixed correction with c = true handles the known 1 reference and does not weaken output equality to global-phase equivalence. -/
example :
    Run (bareOracle (fun b : Bool => b)) (Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit true oneQuery)
      (referenceInput true entangled) =
      referenceInput true (Run (workspaceBitOracle (fun b : Bool => b)) oneQuery entangled) :=
  Qatlib.Concepts.QueryComplexity.DegreeMethod.run_compileCircuit true (fun b : Bool => b) true rfl oneQuery entangled

example (c : Bool) : Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit (I := Bool) (W := Bool) c [] = [] := rfl

/-- The x = true branch performs a bit flip; this must also hold here, where x coincides with the reference true. -/
example :
    Run (bareOracle (fun b : Bool => b)) (Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit true oneQuery)
      (referenceInput true entangled) (((true, true), true), true) = (3 / 5 : ℂ) := by
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.run_compileCircuit true (fun b : Bool => b) true rfl]
  change ApplyGate (workspaceBitOracle (fun b : Bool => b)) entangled ((true, true), true) *
    Ket true true = (3 / 5 : ℂ)
  rw [applyGate_workspaceBitOracle_mk]
  norm_num [entangled, Qatlib.Foundations.PureStateMath.Ket]

/-- The unflipped x = false branch keeps 4i/5; this amplitude check rules out a global minus sign. -/
example :
    Run (bareOracle (fun b : Bool => b)) (Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit true oneQuery)
      (referenceInput true entangled) (((false, true), false), true) =
        (4 / 5 : ℂ) * Complex.I := by
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.run_compileCircuit true (fun b : Bool => b) true rfl]
  change ApplyGate (workspaceBitOracle (fun b : Bool => b)) entangled ((false, true), false) *
    Ket true true = (4 / 5 : ℂ) * Complex.I
  rw [applyGate_workspaceBitOracle_mk]
  norm_num [entangled, Qatlib.Foundations.PureStateMath.Ket]

/-- With the zero reference the same coherent bit flip occurs, and the nonzero target initial value is preserved as well. -/
example :
    Run (bareOracle (fun b : Bool => b)) (Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit false oneQuery)
      (referenceInput false entangled) (((true, true), true), false) = (3 / 5 : ℂ) := by
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.run_compileCircuit false (fun b : Bool => b) false rfl]
  change ApplyGate (workspaceBitOracle (fun b : Bool => b)) entangled ((true, true), true) *
    Ket false false = (3 / 5 : ℂ)
  rw [applyGate_workspaceBitOracle_mk]
  norm_num [entangled, Qatlib.Foundations.PureStateMath.Ket]

/-- Output amplitudes outside the reference are zero, so no residual reference garbage remains. -/
example (q : Data Bool Bool) :
    Run (bareOracle (fun b : Bool => b)) (Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit true oneQuery)
      (referenceInput true entangled) (q, false) = 0 := by
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.run_compileCircuit true (fun b : Bool => b) true rfl]
  simp [referenceInput, TensorState, Qatlib.Foundations.PureStateMath.Ket]

example (c : Bool) : QueryCount (Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit c twoQueries) = 2 ∧
    GateCount (Qatlib.Concepts.QueryComplexity.DegreeMethod.compileCircuit c twoQueries) = 10 := by
  rw [Qatlib.Concepts.QueryComplexity.DegreeMethod.compile_queries, Qatlib.Concepts.QueryComplexity.DegreeMethod.compile_gates]
  norm_num [twoQueries, QueryCount, GateCount]

/-- The value oracle consumes the same non-real-phase entangled input, and the full states agree up to relabeling. -/
example :
    ApplyGate (TensorGate (AddOracle (Qatlib.Concepts.HspRecovery.CyclicRecovery.boolValue (fun b : Bool => b)))
      (1 : Matrix Bool Bool ℂ))
      (relabelState (Qatlib.Concepts.HspRecovery.CyclicRecovery.workspaceValueEquiv Bool Bool) entangled) =
      relabelState (Qatlib.Concepts.HspRecovery.CyclicRecovery.workspaceValueEquiv Bool Bool)
        (ApplyGate (workspaceBitOracle (fun b : Bool => b)) entangled) :=
  Qatlib.Concepts.HspRecovery.CyclicRecovery.coherent_forward (fun b : Bool => b) entangled

def twoRegisterQueries : Circuit (Data (Reg 2) Bool) := [.query, .query]

/-- With 2 address bits and a fixed per-access charge of 3, the two bare queries indeed pay 2*(2+3)=10. -/
example (c : Bool) :
    (compiledLedger c twoRegisterQueries 3).forwardAccesses = 2 ∧
    (compiledLedger c twoRegisterQueries 3).controlledAccesses = 0 ∧
    (compiledLedger c twoRegisterQueries 3).inverseAccesses = 0 ∧
    (compiledLedger c twoRegisterQueries 3).addressBits = 2 ∧
    (compiledLedger c twoRegisterQueries 3).perAccessCharge = 3 ∧
    (compiledLedger c twoRegisterQueries 3).fixedGates = 10 ∧
    (compiledLedger c twoRegisterQueries 3).accessCharge = 10 := by
  norm_num [compiledLedger, Qatlib.Concepts.QueryComplexity.DegreeMethod.compile_queries, Qatlib.Concepts.QueryComplexity.DegreeMethod.compile_gates, twoRegisterQueries,
    QueryCount, GateCount, Qatlib.Concepts.StoppingCore.InterruptBridge.AccessLedger.accessCharge, Qatlib.Concepts.StoppingCore.InterruptBridge.AccessLedger.totalAccesses]

example (c : Bool) : (compiledLedger c twoRegisterQueries 3).freeOfControlInverse :=
  (compiledLedger_no_extra_capability c twoRegisterQueries 3).1

/-- The two measurement branches of the actual adaptive tree query 1 and 2 times, respectively. -/
def adaptiveTree : ObservedCircuit (Fin 2) :=
  .project (Projector ({0} : Finset (Fin 2)))
    (.step .query (.halt false))
    (.step .query (.step .query (.halt true)))

example : observedWellFormed adaptiveTree := by
  exact ⟨projector_isOrthogonalProjector _, trivial, trivial⟩

example (O : Operator 2) (ψ : QState (Fin 2)) :
    (observedTraces O adaptiveTree ψ).map BranchTrace.queries = [1, 2] := by
  rfl

/-- Phase blindness acts on this actual tree, whose paths have different query counts. -/
example (O : Operator 2) :
    observedAcceptance (Complex.I • O) adaptiveTree (Uniform (I := Fin 2)) =
      observedAcceptance O adaptiveTree (Uniform (I := Fin 2)) :=
  Qatlib.Concepts.ShadowModels.ShadowChannel.acceptance_phase Complex.I (by simp) O adaptiveTree _

example (O : Operator 2) :
    observedEventMass (Complex.I • O) adaptiveTree (Uniform (I := Fin 2))
      (fun trace => trace.accepted && decide (trace.queries = 2) &&
        decide (trace.measurements = 1) && decide (trace.outcomes = [(2, 1)])) =
    observedEventMass O adaptiveTree (Uniform (I := Fin 2))
      (fun trace => trace.accepted && decide (trace.queries = 2) &&
        decide (trace.measurements = 1) && decide (trace.outcomes = [(2, 1)])) :=
  Qatlib.Concepts.ShadowModels.ShadowChannel.metadata_event_phase_fin Complex.I (by simp) O adaptiveTree _
    (fun accepted queries _ measurements outcomes =>
      accepted && decide (queries = 2) && decide (measurements = 1) &&
        decide (outcomes = [(2, 1)]))

end Qatlib.Stage.QuerySpace.Regression
