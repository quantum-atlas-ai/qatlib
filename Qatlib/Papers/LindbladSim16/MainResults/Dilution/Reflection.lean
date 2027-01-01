/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Result

@[expose] public section

/-!
# Amplification depends Lipschitz continuously on the initialized columns
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Dilution

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Truncation

variable {D m q r h : ℕ} {J A : Type} {t η : ℝ}
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private theorem reflection_diff {V W : Matrix I K ℂ} (hv : IsIsometry V) (hw : IsIsometry W)
    (h : ‖V-W‖ ≤ η) :
    ‖ReflectionAbout (rangeProjector V) - ReflectionAbout (rangeProjector W)‖ ≤ 4*η := by
  have he : V*Vᴴ - W*Wᴴ = (V-W)*Vᴴ + W*(V-W)ᴴ := by
    rw [Matrix.sub_mul,Matrix.conjTranspose_sub,Matrix.mul_sub]
    abel
  rw [ReflectionAbout,ReflectionAbout,sub_sub_sub_cancel_right,←smul_sub,
    rangeProjector,rangeProjector,norm_smul,Complex.norm_ofNat,he]
  have ha := ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg (V-W))
      ((Matrix.l2_opNorm_conjTranspose V).le.trans (IsIsometry.norm_le_one hv)))).trans h
  have hb := ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg (V-W)ᴴ) (IsIsometry.norm_le_one hw))).trans
      ((Matrix.l2_opNorm_conjTranspose (V-W)).le.trans h)
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ha hb)) zero_le_two).trans_eq (by ring)

/-- No assumption is made about the remaining columns in either
unitary completion. The two isometries are tested in the same basis. -/
theorem reflected_bound {V W : Matrix I K ℂ} (hv : IsIsometry V) (hw : IsIsometry W)
    {P : Matrix I I ℂ} (hp : IsOrthogonalProjector P) (h : ‖V-W‖ ≤ η) :
    ‖ReflectionAbout (rangeProjector V) * ReflectionAbout P * V -
      ReflectionAbout (rangeProjector W) * ReflectionAbout P * W‖ ≤ 5*η := by
  let A := ReflectionAbout (rangeProjector V)
  let B := ReflectionAbout (rangeProjector W)
  let C := ReflectionAbout P
  have hc : ‖C‖ ≤ 1 := l2_norm_unitary_le_one (reflectionAbout_unitary hp)
  have hb : ‖B*C‖ ≤ 1 := l2_norm_unitary_le_one (mul_mem
    (reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hw))
    (reflectionAbout_unitary hp))
  have hd : ‖A-B‖ ≤ 4*η := reflection_diff hv hw h
  have hs : ‖C*V‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc).trans
      (IsIsometry.norm_le_one hv))
  have he : A*C*V - B*C*W = (A-B)*(C*V)+B*C*(V-W) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc A,← Matrix.mul_assoc B]
    abel
  rw [he]
  have h₁ := ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_right (norm_nonneg (A-B)) hs)).trans hd
  have h₂ := ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_of_le_one_left (norm_nonneg (V-W)) hb)).trans h
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

end Qatlib.Papers.LindbladSim16.MainResults.Dilution
