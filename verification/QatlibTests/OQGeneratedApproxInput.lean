/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativeApproxInput
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.NativeNeumannResolvent
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.RationalCircle
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.HouseholderRotationTable
public import Qatlib.Concepts.MatrixContour.ContourCalc.ContourModel

@[expose] public section


open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
/-! Original unscaled input error is compared before the Neumann polynomial.
encodedInput names the actual oracle compression for proof only; it is not
a classical controller input or an unknown matrix installed as a known gate. -/
set_option autoImplicit false
noncomputable section
namespace QatlibTests.GeneratedApproxInput
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Concepts.MatrixContour.ContourCalc Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Prep Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann

open Qatlib.Foundations.PureStateMath Matrix
open scoped Matrix.Norms.L2Operator
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- The finite construction in `NativeApproxInput` satisfies `consume_encodedInput_exact` under the displayed hypotheses. -/
theorem consume_encodedInput_exact (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (α e : ℝ) (hbe : BlockEncoding A U F F α e) :
    BlockEncoding (encodedInput U F α) U F F α 0 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.encodedInput_exact A U F α e hbe

/-- The estimate `input_norm_bound` retains the actual parameter, input-error and normalization budgets. -/
theorem consume_input_norm_bound (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (α e : ℝ) (hbe : BlockEncoding A U F F α e) : ‖A‖≤α+e := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.input_norm_bound A U F α e hbe

/-- The finite construction in `NativeApproxInput` satisfies `reference_shift_perturb` under the displayed hypotheses. -/
theorem consume_reference_shift_perturb (A At : Matrix I I ℂ) (B e : ℝ) (z : ℂ)
    (hB : 0<B) (he : ‖At-A‖≤e) :
    ‖referenceShiftBlock At B z-referenceShiftBlock A B z‖≤e/B := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.reference_shift_perturb A At B e z hB he

/-- The estimate `native_approx_input_shift_error` retains the actual parameter, input-error and normalization budgets. -/
theorem consume_native_approx_input_shift_error
    (ps : Fin 7 → Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle) (p : Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle) (slack : Bool)
    (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ) (α B e : ℝ) (z : ℂ)
    (hbe : BlockEncoding A U F F α e) (hB : 0<B) :
    ProjectedUnitaryEncoding (nativeShiftBlock ps p slack (encodedInput U F α) α)
      (evaluate (nativeDataQuery U) (nativeExpandedBodyWord ps p slack))
      (nativeDataFrame F) (nativeDataFrame F) ∧
    ‖nativeShiftBlock ps p slack (encodedInput U F α) α-referenceShiftBlock A B z‖≤
      nativeCoefficientError ps p slack α B z+e/B := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.native_approx_input_shift_error ps p slack A U F α B e z hbe hB

/-- The estimate `approximate_reference_contraction` retains the actual parameter, input-error and normalization budgets. -/
theorem consume_approximate_reference_contraction (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (α B e : ℝ) (z : ℂ) (hbe : BlockEncoding A U F F α e)
    (hB : 0<B) (hbound : α+e+‖z‖≤B) : ‖referenceShiftBlock A B z‖≤1 := by
  exact Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data.approximate_reference_contraction A U F α B e z hbe hB hbound

end QatlibTests.GeneratedApproxInput
