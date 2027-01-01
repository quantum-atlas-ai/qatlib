/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Parameters
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Loss

@[expose] public section

/-!
# Column estimates for the truncated and complete lists

The full mass bounds the norm of both columns. The squared norm of their
difference is controlled by the actual tail, so no dimension-dependent
change of norms or heuristic concentration approximation is used.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Truncation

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

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

variable {n h : ℕ}

theorem columns_bound [Fintype J] (K : J → Operator D) :
    ‖columns K‖^2 ≤ ∑ j, ‖K j‖^2 := by
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,columns_gram]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (Matrix.l2_opNorm_conjTranspose_mul_self (K j)).le.trans_eq (sq _).symm)

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

omit [DecidableEq J] [DecidableEq A] in
theorem rows_energy : ‖columns R.op‖^2 ≤ R.weight := by
  refine (columns_bound _).trans (Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (l2_norm_unitary_le_one (R.unitary j a))

omit [DecidableEq A] in
theorem full_norm (hw : R.weight^n ≤ 4) : ‖columns (word (n := n) R.op)‖ ≤ 2 := by
  have h₁ (j : Fin n → J) : ‖word R.op j‖ ≤ ∏ i, R.mass (j i) := by
    rw [← component_op,← component_mass]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (l2_norm_unitary_le_one (action_unitary R a))
  have h₂ := Fintype.prod_sum (fun _ : Fin n => fun j => R.mass j ^ 2)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow] at h₂
  apply le_of_sq_le_sq _ zero_le_two
  refine (columns_bound _).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h₁ j) 2)).trans ?_
  rw [← h₂]
  exact hw.trans_eq (by norm_num)

theorem retained_norm (h : ℕ) (hw : R.weight^n ≤ 4) :
    ‖columns (retained R z h (n := n))‖ ≤ 2 := by
  apply le_of_sq_le_sq _ zero_le_two
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,
    gram_of_map (retained_map R z n h),Matrix.l2_opNorm_conjTranspose_mul_self,← sq]
  exact ((rows_energy (compressed R z n h)).trans (compressed_weight R z n h)).trans
    (hw.trans_eq (by norm_num))

theorem lost_norm {η : ℝ} (hη : 0 ≤ η) (ht : tail z (law R) n h ≤ η^2) :
    ‖columns (retained R z h (n := n)) - columns (word R.op)‖ ≤ η := by
  rw [norm_sub_rev]
  apply le_of_sq_le_sq _ hη
  let K := fun j : Fin n → J => word R.op j - retained R z h j
  change ‖columns K‖^2 ≤ η^2
  exact (columns_bound K).trans ((Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (row_error R z h j) 2).trans
      ((loss_squares R z n h).trans ht))

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
