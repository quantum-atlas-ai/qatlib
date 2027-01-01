/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding.Weight

@[expose] public section

/-!
# Total variation of unnormalized preparation weights
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding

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

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- Weighted sum of discarded row masses is the original measured tail
multiplied by the uncompressed preparation denominator. -/
theorem weighted (r h : ℕ) :
    (∑ j : Fin r → J, original R j * loss R z h j) = tail z (law R) r h := by
  simp only [loss,Finset.mul_sum]
  rw [Finset.sum_comm,tail]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : h < count z a
  · rw [Finset.sum_eq_single (labels a),law_product]
    · simp [component,ha,original]
    · intro j _ hj
      simp [component,Ne.symm hj]
    · simp
  · simp [ha]

/-- The new denominator loses at most twice the weight of discarded
words, including the renormalization within each purifier row. -/
theorem weight_loss (r h : ℕ) :
    R.weight^r - (compressed R z r h).weight ≤ 2 * tail z (law R) r h := by
  rw [← original_weight,← kept_weight,← weighted,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← split R z h j]
  linarith only [sq_nonneg (loss R z h j)]

/-- The new law at an occupied address is pointwise dominated by the
old law, before dividing each by its total weight. -/
theorem dominated (a : Small z r h) :
    law (compressed R z r h) (address a,a) ≤ ∏ i, law R (a.val i) := by
  rw [law_product]
  have hc : (compressed R z r h).coeff (address a) a = scalar R a.val := by
    change component R (labels a.val) a.val = _
    exact ite_eq_left rfl
  rw [law,hc]
  exact mul_le_mul_of_nonneg_right (compressed_mass R z (address a)) (norm_nonneg _)

end Qatlib.Papers.LindbladSim16.MainResults.ControlEncoding
