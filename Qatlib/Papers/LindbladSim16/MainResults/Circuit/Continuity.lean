/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Discard

@[expose] public section

/-!
# Diamond continuity of a discarded column matrix

One column may fail to be isometric. The second-order change in its
norm is retained in the continuity estimate.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Circuit

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.RepeatedLind23.MainResults.Signal (Terms)
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP

variable {D m q : ℕ}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {A B J : Type}

open Qatlib.Papers.RepeatedLind23.MainResults.Signal (trace_left)
open Qatlib.Concepts.BlockEncoding.Encoding

variable [Fintype A] [DecidableEq A]

private theorem joint_bound {I H : Type} [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] (V W : Matrix H I ℂ) (X : Matrix I I ℂ) :
    (V * X * Vᴴ - W * X * Wᴴ).traceNorm ≤
      (‖V‖+‖W‖)*‖V-W‖*X.traceNorm := by
  have he : V * X * Vᴴ - W * X * Wᴴ =
      (V-W) * X * Vᴴ + W * X * (V-W)ᴴ := by
    rw [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  exact ((Matrix.traceNorm_add_le _ _).trans
    (add_le_add (rectangular _ _ _) (rectangular _ _ _))).trans_eq (by ring)

theorem discard_error (V W : Matrix (A × Fin D) (Fin D) ℂ) {r : ℕ} (X : Joint D r) :
    (tensorLeft (discard V - discard W) X).traceNorm ≤
      (‖V‖+‖W‖)*‖V-W‖*X.traceNorm := by
  rw [diamond_tensorLeft_map_sub,discard_reference,discard_reference,← Matrix.traceLeft_sub]
  refine ((trace_left _).trans (joint_bound _ _ X)).trans ?_
  rw [← lifted_sub]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (add_le_add (lifted_norm V r) (lifted_norm W r)) (lifted_norm _ r)
      (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))) (Matrix.traceNorm_nonneg _)

/-- Full-diamond version of the one-sided isometric continuity estimate. -/
theorem discard_diamond {V W : Matrix (A × Fin D) (Fin D) ℂ}
    (hv : IsIsometry V) {b : ℝ} (h : ‖V-W‖ ≤ b) :
    finiteDiamondNorm (discard V - discard W) ≤ ENNReal.ofReal ((2+b)*b) := by
  have hb := (norm_nonneg _).trans h
  have hk := IsIsometry.norm_le_one hv
  have hw : ‖W‖ ≤ 1+b := by
    refine (norm_le_norm_sub_add W V).trans ?_
    rw [norm_sub_rev,add_comm]
    exact add_le_add hk h
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (by positivity)).mpr ?_
  intro r X
  exact (discard_error V W X).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith only [hk,hw]) h (norm_nonneg _) (by positivity))
    (Matrix.traceNorm_nonneg _))

end Qatlib.Papers.LindbladSim16.MainResults.Circuit
