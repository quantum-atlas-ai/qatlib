/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Star.Blocks
public import Qatlib.Papers.LindbladSim16.MainResults.Star.Taylor

@[expose] public section

/-!
# Specification-size bounds for the two physical exponents

The original jump list is used without splitting it into separate
coupling steps. The cost below is uniform in the ancilla dimension.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

/-- Convenient dimensionless square-root scale for one step. -/
def root (S : Spec D m) (t : ℝ) := Real.sqrt (t*S.size)

variable (S : Spec D m)

theorem root_nonneg (t : ℝ) : 0 ≤ root S t := Real.sqrt_nonneg _

theorem root_sq (ht : 0 ≤ t) : root S t ^ 2 = t*S.size :=
  Real.sq_sqrt (mul_nonneg ht S.size_nonneg)

theorem jumps_norm : ‖jumps S‖ ^ 2 ≤ S.rate := by
  rw [sq,←Matrix.l2_opNorm_conjTranspose_mul_self,jumps_gram]
  exact S.gram_norm

theorem arrow_norm : ‖arrow S‖ ≤ 2 * Real.sqrt S.size := by
  have h : ‖jumps S‖ ≤ Real.sqrt S.size :=
    Real.le_sqrt_of_sq_le ((jumps_norm S).trans (le_add_of_nonneg_left (norm_nonneg _)))
  rw [arrow]
  refine (norm_add_le _ _).trans ?_
  refine ((add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _))).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose]
  linarith only [h,mul_le_of_le_one_left (norm_nonneg (jumps S)) (seed_norm D m)]

theorem coupling_bound (ht : 0 ≤ t) :
    ‖exponent (arrow S) (Real.sqrt t)‖ ≤ 2*root S t := by
  rw [exponent_norm _ (Real.sqrt_nonneg _),root,Real.sqrt_mul ht]
  exact (mul_le_mul_of_nonneg_left (arrow_norm S) (Real.sqrt_nonneg t)).trans_eq (by ring)

theorem energy_bound (ht : 0 ≤ t) :
    ‖exponent S.ham t‖ ≤ root S t ^ 2 := by
  rw [exponent_norm _ ht,root_sq S ht]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right S.rate_nonneg) ht

end Qatlib.Papers.LindbladSim16.MainResults.Star
