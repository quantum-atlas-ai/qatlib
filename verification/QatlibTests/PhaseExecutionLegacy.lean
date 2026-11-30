/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Trace
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Rational
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Backend
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Response
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Table
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Search
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Program
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.OriginalContract
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Fallback
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Diagnostic
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Budget
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.LegacyLink
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.Certified

@[expose] public section


open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace QatlibTests.PhaseExecutionLegacy
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.LocalMachine.LocalTransport
open Matrix Polynomial
open scoped Classical BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution

/-- Complete fixed OQ legacy diagnostic statement with every quantified input and premise. -/
theorem contract_zeroLegacyCost_poly (P : PhaseRecoveryProgram) : (zeroLegacyCost P).PolyBounded := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.zeroLegacyCost_poly P

/-- Complete fixed OQ legacy diagnostic statement with every quantified input and premise. -/
theorem contract_zeroLegacyCost_certified_iff (P : PhaseRecoveryProgram) (e : EffectivePhaseInput) :
    (zeroLegacyCost P).CertifiedAt e ↔ P.CertifiedAt e := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.zeroLegacyCost_certified_iff P e

/-- Complete fixed OQ legacy diagnostic statement with every quantified input and premise. -/
theorem contract_zeroLegacyCost_word_iff (P : PhaseRecoveryProgram) (e : EffectivePhaseInput) :
    (zeroLegacyCost P).WordConnectedAt e ↔ P.WordConnectedAt e := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.zeroLegacyCost_word_iff P e

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_zeroLegacyCost_not_linked (model : PriceModel) (program : PhaseRecoveryProgram)
    (input : EffectivePhaseInput) :
    ¬ LegacyEnumLinkedAt model (zeroLegacyCost program) input := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.zeroLegacyCost_not_linked model program input

/-- Complete new execution API statement with every quantified input and premise. -/
theorem contract_sign_declared_formula_not_linked (model : PriceModel)
    (program : PhaseRecoveryProgram) (eps : ℚ) (heps : 0<eps) (hsmall : eps<1)
    (hcost : program.bitCost (signPhaseInput 1 eps) =
      ((signPhaseInput 1 eps).deg+1)*(phaseToleranceBits eps+1)) :
    ¬ LegacyEnumLinkedAt model program (signPhaseInput 1 eps) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.PhaseExecution.sign_declared_formula_not_linked model program eps heps hsmall hcost

end QatlibTests.PhaseExecutionLegacy
