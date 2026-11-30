/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativeApproxResolvent
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.DefectPolynomial
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.SharedOriginalOracle
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.UniformEncoding
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativeApproxInput
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.RationalCircle
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.HouseholderRotationTable
public import Qatlib.Concepts.MatrixContour.ContourCalc.ContourModel

@[expose] public section

open Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.RandCompile.ChannelBudget
/-! The same original controlled-oracle word approximates the resolvent of
true A, with input error added before the same Neumann polynomial. -/
set_option autoImplicit false
noncomputable section
namespace QatlibTests.GeneratedApproxResolvent
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Concepts.MatrixContour.ContourCalc Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Prep

open Qatlib.Foundations.PureStateMath Matrix
open scoped Matrix.Norms.L2Operator
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
/-- The finite construction in `NativeApproxResolvent` satisfies `native_approx_input_neumann_resolvent` under the displayed hypotheses. -/
theorem consume_native_approx_input_neumann_resolvent
    (b : ℕ) (hb : 0 < b)
    (ps : Fin 7 → Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle) (p : Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle) (slack : Bool)
    (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ)
    (α B r e : ℝ) (z : ℂ)
    (hbe : BlockEncoding A U F F α e) (hB : 0 < B)
    (hbound : α + e + ‖z‖ ≤ B) (hr : 0 < r)
    (hsep : ∀ w ∈ matrixNumericalRange A, r ≤ ‖z-w‖) :
    WellFormedAdjointCircuit (nativeOriginalNeumannWord b hb F ps p slack) ∧
    ProjectedUnitaryEncoding
      (((b : ℂ)⁻¹) • leftDefectNeumann (nativeShiftBlock ps p slack (encodedInput U F α) α) b)
      (evaluate (uniformNeumannOracle b (nativeDataQuery U))
        (nativeOriginalNeumannWord b hb F ps p slack))
      (uniformNeumannFrame b hb (nativeDataFrame F))
      (uniformNeumannFrame b hb (nativeDataFrame F)) ∧
    ‖((B⁻¹ : ℝ) : ℂ) • leftDefectNeumann (nativeShiftBlock ps p slack (encodedInput U F α) α) b -
      matrixResolvent A z‖ ≤
      ((b : ℝ)^2 * (nativeCoefficientError ps p slack α B z+e/B) +
        reciprocalError (jointResolventCondition B r)⁻¹ b) / B ∧
    adjointQueryCount (nativeOriginalNeumannWord b hb F ps p slack) = 2*b-1 ∧
    adjointGateCount (nativeOriginalNeumannWord b hb F ps p slack) =
      2*b + (2*b-1)*(436+(if slack then 1 else 0)) := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.native_approx_input_neumann_resolvent b hb ps p slack A U F α B r e z hbe hB hbound hr hsep

end QatlibTests.GeneratedApproxResolvent
