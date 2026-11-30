/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.KernelFamily
public import Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.PauliPairBound
public import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.BlockHelpers.TriangularPolynomialContraction
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.BlockHelpers.PaddedShiftCompression
public import Qatlib.Concepts.CodingDecoding.CssRecovery.LinearHelpers
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGram
public import Mathlib.Tactic

@[expose] public section


/-!
# Regression Checks for Matrix Factor and Kernel Lemmas

Re-proves a batch of matrix-side lemmas on concrete instances: a Schur tensor block lower bound, a triangular polynomial contraction bound, a padded shift compression identity, a sharp Gram-radius bound for anticommuting pairs, and a finite linear-matrix-hash correction identity.
-/
set_option autoImplicit false
set_option warningAsError true
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
namespace QatlibTests.MatrixRegression
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder
example (z : Fin 3 → ℂ) : 3*(∑ i, Complex.normSq (z i)) ≤
    (dotProduct (star z) (Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock 1 2 (-1) 3 3 4 *ᵥ z)).re :=
  Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1_schur_lower 1 2 (-1) 3 3 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) z
example (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ‖Matrix.fromBlocks A B 0 A‖ ≤ 1) : ‖B+A*A‖ ≤ 1 :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.TriangularPolynomialContraction.triangular_joint_polynomial_norm_le_one A B h
example (coeff : ℕ → ℂ) :
    (Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.prefixFrame (show 3≤7 by decide))ᴴ *
      Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.finitePolynomial 4 coeff (Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.cyclicStep 7 1) *
      Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.prefixFrame (show 3≤7 by decide) =
      Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.finitePolynomial 4 coeff (Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.truncatedStep 3 1) :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.prefix_cyclic_polynomial (by decide) 4 (by decide) coeff
example : Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.truncatedStep 3 3 = 0 :=
  Qatlib.Concepts.MatrixAccess.MatrixBackend.PaddedShiftCompression.truncatedStep_eq_zero_of_le 3 3 (by decide)
example (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hp : P.IsHermitian) (hq : Q.IsHermitian) (hp2 : P*P=1) (hq2 : Q*Q=1)
    (ha : P*Q= -(Q*P)) : ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q 0 0 1 1‖ ≤
      Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius 0 :=
  Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharp_gram_operator_norm P Q 1 0 0 hp hq hp2 hq2 ha (by norm_num)
example {I : Type*} [Fintype I] [DecidableEq I] (P G Gi C Ci : Matrix I I ℂ)
    (hGGi : G*Gi=1) (hGiG : Gi*G=1) (hCCi : C*Ci=1) (hCiC : Ci*C=1)
    (hCP : Commute C P) (x : I→ℂ) :
    (Gi*P*Gi) *ᵥ x=0 ↔ ∃ y : I→ℂ, P *ᵥ y=0 ∧ (G*C) *ᵥ y=x :=
  Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.correctedLocal_zero_iff P G Gi C Ci hGGi hGiG hCCi hCiC hCP x
example (S T rho : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hSS : S*S=1) (hTT : T*T=1) (hAnti : S*T+T*S=0)
    (hR : rho.PosSemidef) (ht : Matrix.trace rho=1) :
    Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.anticommutingPairGap ≤
      Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.involutionCheck S) rho +
      Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.traceEnergy (Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.involutionCheck T) rho :=
  Qatlib.Concepts.CodingDecoding.FamilyAssembly.FilteredKernels.anticommutingPair_traceEnergy_lower S T rho hS hT hSS hTT hAnti hR ht
example (A : Matrix (Fin 2) (Fin 3) ℂ) (x : Fin 2→ℂ) (g : Fin 3→Fin 2→ℂ)
    (digits : Fin 3→ℂ) (k : ℂ) (u : Fin 3→ℂ)
    (hb : Qatlib.Concepts.CodingDecoding.CssRecovery.LinearSyndrome.finiteLinearMatrixHash A x=u+(fun j=>k*digits j))
    (hg : ∀ p j, Qatlib.Concepts.CodingDecoding.CssRecovery.LinearSyndrome.finiteLinearMatrixHash A (g p) j=if p=j then k else 0) :
    Qatlib.Concepts.CodingDecoding.CssRecovery.LinearSyndrome.finiteLinearMatrixHash A (fun i=>x i-∑ p,digits p*g p i)=u :=
  Qatlib.Concepts.CodingDecoding.CssRecovery.LinearSyndrome.finite_linear_matrix_hash_scaled_grid_correction A x g digits k u hb hg

end QatlibTests.MatrixRegression
