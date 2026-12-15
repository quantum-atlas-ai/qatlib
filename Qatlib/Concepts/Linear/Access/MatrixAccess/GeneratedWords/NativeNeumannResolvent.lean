/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.MatrixAccess.GeneratedWords.NativeNeumannConsumer
public import Qatlib.Concepts.Linear.Access.MatrixAccess.GeneratedWords.NormalizationBarrier
public import Qatlib.Concepts.Linear.Access.MatrixAccess.GeneratedWords.Neumann.DefectPolynomial
public import Qatlib.Concepts.Linear.Access.MatrixAccess.GeneratedWords.Neumann.SharedOriginalOracle
public import Qatlib.Concepts.Linear.Access.MatrixAccess.GeneratedWords.Neumann.UniformEncoding
public import Qatlib.Concepts.Linear.Access.MatrixAccess.NativeWords.RationalCircle
public import Qatlib.Concepts.Linear.Access.MatrixAccess.NativeWords.HouseholderRotationTable
public import Qatlib.Concepts.Operator.Functions.MatrixContour.ContourCalc.ContourModel

@[expose] public section

open Qatlib.Foundations.QueryWordCore.Circuit

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.RandCompile.ChannelBudget

/-! Single-node original-input Neumann resolvent candidate.  The physical
word, its coefficient error, and the ideal resolvent tail refer to the same
matrix, original oracle, and common frame. -/
set_option autoImplicit false
noncomputable section

namespace Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords Qatlib.Foundations.OpCalculus.ContourCalc Qatlib.Concepts.MatrixContour.ContourCalc Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords

open Qatlib Matrix

open scoped Matrix.Norms.L2Operator

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

/-- An exact block encoding with common frame `F` and scale `α` bounds the operator norm of `A` by `α`. -/
private theorem exact_original_norm (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (α : ℝ) (hbe : BlockEncoding A U F F α 0) : ‖A‖ ≤ α := by
  have hc := Qatlib.Concepts.BlockEncoding.EncodingCore.l2_norm_compress_le_one hbe.left_isometry hbe.unitary hbe.right_isometry
  have hs : ‖α • compress F U F‖ ≤ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hbe.normalization_pos]
    exact (mul_le_mul_of_nonneg_left hc hbe.normalization_pos.le).trans_eq (mul_one α)
  calc
    ‖A‖ = ‖(A - α • compress F U F) + α • compress F U F‖ := by rw [sub_add_cancel]
    _ ≤ ‖A - α • compress F U F‖ + ‖α • compress F U F‖ := norm_add_le _ _
    _ ≤ α := by linarith [hbe.error_le]

/-- The reference shift at `z` equals the matrix shift `z • 1 - A` multiplied by `B⁻¹` as a complex scalar. -/
private theorem reference_shift_eq (A : Matrix I I ℂ) (B : ℝ) (z : ℂ) :
    referenceShiftBlock A B z = ((B⁻¹ : ℝ) : ℂ) • matrixShift A z := by
  simp only [referenceShiftBlock, matrixShift, smul_sub, smul_smul,
    Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

/-- With an exact common-frame input encoding and a positive `B` at least `α + ‖z‖`, the normalized shift of `A` at `z` is a contraction. -/
private theorem reference_shift_norm (A : Matrix I I ℂ) (U : Matrix H H ℂ)
    (F : Matrix H I ℂ) (α B : ℝ) (z : ℂ)
    (hbe : BlockEncoding A U F F α 0) (hB : 0 < B)
    (hbound : α + ‖z‖ ≤ B) : ‖referenceShiftBlock A B z‖ ≤ 1 := by
  have hA := exact_original_norm A U F α hbe
  have hz : ‖z • (1 : Matrix I I ℂ)‖ ≤ ‖z‖ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le (I := I)) (norm_nonneg z)).trans_eq
      (mul_one ‖z‖)
  have hshift : ‖matrixShift A z‖ ≤ B := by
    change ‖z • (1 : Matrix I I ℂ) - A‖ ≤ B
    calc
      _ ≤ ‖z • (1 : Matrix I I ℂ)‖ + ‖A‖ := norm_sub_le _ _
      _ ≤ B := by linarith
  rw [reference_shift_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hB)]
  exact (mul_le_mul_of_nonneg_left hshift (inv_nonneg.mpr hB.le)).trans_eq
    (inv_mul_cancel₀ hB.ne')

/-- The same original-data Neumann word has a certified single-node resolvent
error, assuming a true numerical-range separation and known scale.  The
error is measured after interpreting the encoded block at scale b/B.  Known
gate counts remain mixed macros/native instructions, not primitive counts. -/
theorem native_original_neumann_resolvent
    (b : ℕ) (hb : 0 < b)
    (ps : Fin 7 → Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle) (p : Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.Circle) (slack : Bool)
    (A : Matrix I I ℂ) (U : Matrix H H ℂ) (F : Matrix H I ℂ)
    (α B r : ℝ) (z : ℂ)
    (hbe : BlockEncoding A U F F α 0) (hB : 0 < B)
    (hbound : α + ‖z‖ ≤ B) (hr : 0 < r)
    (hsep : ∀ w ∈ matrixNumericalRange A, r ≤ ‖z-w‖) :
    WellFormedAdjointCircuit (nativeOriginalNeumannWord b hb F ps p slack) ∧
    ProjectedUnitaryEncoding
      (((b : ℂ)⁻¹) • Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann (nativeShiftBlock ps p slack A α) b)
      (evaluate (Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.uniformNeumannOracle b (nativeDataQuery U))
        (nativeOriginalNeumannWord b hb F ps p slack))
      (Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.uniformNeumannFrame b hb (nativeDataFrame F))
      (Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.uniformNeumannFrame b hb (nativeDataFrame F)) ∧
    ‖((B⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann (nativeShiftBlock ps p slack A α) b -
      matrixResolvent A z‖ ≤
      ((b : ℝ)^2 * nativeCoefficientError ps p slack α B z +
        reciprocalError (jointResolventCondition B r)⁻¹ b) / B ∧
    adjointQueryCount (nativeOriginalNeumannWord b hb F ps p slack) = 2*b-1 ∧
    adjointGateCount (nativeOriginalNeumannWord b hb F ps p slack) =
      2*b + (2*b-1)*(436+(if slack then 1 else 0)) := by
  let S := referenceShiftBlock A B z
  let X := nativeShiftBlock ps p slack A α
  let κ := jointResolventCondition B r
  have hS : ‖S‖ ≤ 1 := reference_shift_norm A U F α B z hbe hB hbound
  have hw := native_neumann_shift_error_consumer b hb ps p slack A U F α B z hbe hS
  have hinput := native_original_shift_coefficient_error ps p slack A U F α B z hbe
  have hX : ‖X‖ ≤ 1 := by
    change ‖identityCoefficient ps p slack • (1 : Matrix I I ℂ) +
      (oracleCoefficient ps p slack / (α : ℂ)) • A‖ ≤ 1
    rw [← hinput.1.encoded]
    exact (compress_norm_le hinput.1.left_isometry hinput.1.right_isometry _).trans
      (unitary_norm_le_one hinput.1.unitary)
  have hd : ‖X-S‖ ≤ nativeCoefficientError ps p slack α B z := hinput.2
  have hpoly : ‖Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann X b - Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b‖ ≤
      (b : ℝ)^2 * nativeCoefficientError ps p slack α B z :=
    (leftDefectNeumann_perturbation X S b hX hS).trans
      (mul_le_mul_of_nonneg_left hd (sq_nonneg (b : ℝ)))
  have hκ2 : 2 ≤ κ := le_max_left _ _
  have hκ : 0 < κ := by linarith
  have hκ1 : κ⁻¹ ≤ 1 := (inv_le_one₀ hκ).mpr (by linarith)
  have hi : κ⁻¹ ≤ r / B := by
    have hh := (inv_le_inv₀ hκ (div_pos hB hr)).mpr (le_max_right 2 (B / r))
    simpa only [inv_div] using hh
  have hsing (i : Fin (Fintype.card I)) : κ⁻¹ ≤ matrixSingularValues S i := by
    apply hi.trans
    have hh := normalized_matrixShift_lower_bound A z B r hB hsep (rightSingularBasis S i)
    rw [← reference_shift_eq] at hh
    change (r / B) * ‖rightSingularBasis S i‖ ≤ ‖S.toEuclideanLin (rightSingularBasis S i)‖ at hh
    simpa only [norm_rightSingularBasis, norm_apply_rightSingularBasis, mul_one] using hh
  have hc : ((B⁻¹ : ℝ) : ℂ) * (B : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hB.ne', Complex.ofReal_one]
  have hforward : S * ((B : ℂ) • matrixResolvent A z) = 1 := by
    dsimp only [S]
    rw [reference_shift_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (joint_matrixResolvent_inverse A z r hr hsep).1, hc, one_smul]
  have hbackward : ((B : ℂ) • matrixResolvent A z) * S = 1 := by
    dsimp only [S]
    rw [reference_shift_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (joint_matrixResolvent_inverse A z r hr hsep).2, mul_comm (B : ℂ), hc, one_smul]
  have hpseudo : matrixPseudoinverse S = (B : ℂ) • matrixResolvent A z :=
    matrixPseudoinverse_eq_of_twoSidedInverse S _ hforward hbackward
  have htail := reciprocalMatrixApprox_error_le S (inv_pos.mpr hκ) hκ1
    (fun i => (matrixSingularValues_le_spectralNorm _ i).trans hS)
    (fun i _ => hsing i) b
  rw [← Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann_eq_reciprocalMatrixApprox, hpseudo] at htail
  have ht : ((B⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b - matrixResolvent A z =
      ((B⁻¹ : ℝ) : ℂ) • (Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b - (B : ℂ) • matrixResolvent A z) := by
    rw [smul_sub, smul_smul, hc, one_smul]
  have htail' : ‖((B⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b - matrixResolvent A z‖ ≤
      reciprocalError κ⁻¹ b / B := by
    rw [ht, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hB)]
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hB.le)
  have herr : ‖((B⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann X b - matrixResolvent A z‖ ≤
      ((b : ℝ)^2 * nativeCoefficientError ps p slack α B z + reciprocalError κ⁻¹ b) / B := by
    have hdecomp : ((B⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann X b - matrixResolvent A z =
        ((B⁻¹ : ℝ) : ℂ) • (Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann X b - Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b) +
          (((B⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b - matrixResolvent A z) := by
      rw [smul_sub]
      abel
    rw [hdecomp]
    calc
      _ ≤ ‖((B⁻¹ : ℝ) : ℂ) • (Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann X b - Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b)‖ +
          ‖((B⁻¹ : ℝ) : ℂ) • Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Neumann.leftDefectNeumann S b - matrixResolvent A z‖ := norm_add_le _ _
      _ ≤ B⁻¹ * ((b : ℝ)^2 * nativeCoefficientError ps p slack α B z) +
          reciprocalError κ⁻¹ b / B := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
        exact add_le_add (mul_le_mul_of_nonneg_left hpoly (inv_nonneg.mpr hB.le)) htail'
      _ = _ := by rw [add_div]; ring
  exact ⟨hw.1, hw.2.1, herr, hw.2.2.2⟩

end Qatlib.Concepts.MatrixAccess.MatrixBackend.GeneratedWords.Data
