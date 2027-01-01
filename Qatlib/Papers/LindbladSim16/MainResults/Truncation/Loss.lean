/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Rows
public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Moment

@[expose] public section

/-!
# Estimating the omitted part of each Kraus row

The scalar loss is an upper bound on the operator error of the word.
Its square is estimated using the full mass of the same row.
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

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- Absolute coefficient mass removed from one row. -/
def loss (h : ℕ) (j : Fin n → J) :=
  ∑ a, if h < count z a then ‖component R j a‖ else 0

theorem loss_nonneg (h : ℕ) (j : Fin n → J) : 0 ≤ loss R z h j := by
  refine Finset.sum_nonneg fun a _ => ?_
  split <;> simp

theorem loss_le (h : ℕ) (j : Fin n → J) : loss R z h j ≤ ∏ i, R.mass (j i) := by
  rw [← component_mass,loss]
  refine Finset.sum_le_sum fun a _ => ?_
  split <;> simp

theorem row_difference (h : ℕ) (j : Fin n → J) :
    word R.op j - retained R z h j =
      ∑ a, if h < count z a then component R j a • action R a else 0 := by
  rw [← component_op,retained,sum_small z h (fun a => component R j a • action R a),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : count z a ≤ h
  · simp [ha,not_lt.mpr ha]
  · simp [ha,lt_of_not_ge ha]

theorem row_error (h : ℕ) (j : Fin n → J) :
    ‖word R.op j - retained R z h j‖ ≤ loss R z h j := by
  rw [row_difference,loss]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (l2_norm_unitary_le_one (action_unitary R a))
  · simp

omit [Fintype J] [DecidableEq J] [DecidableEq A] in
theorem law_product (a : Fin n → J × A) :
    (∏ i, law R (a i)) = (∏ i, R.mass ((labels a) i)) * ‖scalar R a‖ := by
  simp only [law,labels,scalar,norm_prod,Finset.prod_mul_distrib]

/-- The total squared lost mass across rows is bounded by the
unnormalized tail of the measured control distribution. -/
theorem loss_squares (n h : ℕ) :
    (∑ j : Fin n → J, loss R z h j ^ 2) ≤ tail z (law R) n h := by
  have hs (j : Fin n → J) : loss R z h j ^ 2 ≤ (∏ i, R.mass (j i)) * loss R z h j := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (loss_le R z h j) (loss_nonneg R z h j)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)).trans_eq ?_
  simp only [loss,Finset.mul_sum]
  rw [Finset.sum_comm,tail]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : h < count z a
  · rw [Finset.sum_eq_single (labels a),law_product]
    · simp [component,ha]
    · intro j _ hj
      simp [component,Ne.symm hj]
    · simp
  · simp [ha]

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
