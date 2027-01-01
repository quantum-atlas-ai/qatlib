/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Truncation.Columns

@[expose] public section

/-!
# Gram and diamond effects of projecting out high-weight words

The comparison is made before the amplified circuit is constructed.
Only one application of the compressed row expansion is needed in each
forward traversal, with its own success parameters.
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

private theorem gram_error {I : Type} [Fintype I] [DecidableEq I]
    {U V : Matrix I (Fin D) ℂ} {η : ℝ} (hu : ‖U‖ ≤ 2) (hv : ‖V‖ ≤ 2)
    (h : ‖U-V‖ ≤ η) : ‖Uᴴ*U - Vᴴ*V‖ ≤ 4*η := by
  have he : Uᴴ*U - Vᴴ*V = Uᴴ*(U-V) + (U-V)ᴴ*V := by
    rw [Matrix.mul_sub,Matrix.conjTranspose_sub,Matrix.sub_mul]
    abel
  rw [he]
  refine ((norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _)
    (Matrix.l2_opNorm_mul _ _))).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose]
  have hη := (norm_nonneg _).trans h
  exact (add_le_add (mul_le_mul hu h (norm_nonneg _) zero_le_two)
    (mul_le_mul h hv (norm_nonneg _) hη)).trans_eq (by ring)

theorem one_defect [Fintype J] (K : J → Operator D) :
    errorGram K 1 = (columns K)ᴴ * columns K - 1 := by
  have h := kraus_power K 1
  rw [pow_one] at h
  rw [gram_of_map h,columns_gram,errorGram]

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- The defect of the truncated list before amplification. -/
theorem compressed_defect {b η : ℝ} (hη : 0 ≤ η) (ht : tail z (law R) n h ≤ η^2)
    (hw : R.weight^n ≤ 4) (hb : ‖errorGram R.op n‖ ≤ b) :
    ‖errorGram (compressed R z n h).op 1‖ ≤ b+4*η := by
  rw [one_defect,← gram_of_map (retained_map R z n h)]
  let V := columns (word R.op (n := n))
  let U := columns (retained R z h (n := n))
  have ha := gram_error (retained_norm R z h hw) (full_norm R hw) (lost_norm R z hη ht)
  have he : ‖Vᴴ * V - 1‖ ≤ b := by
    unfold V
    rw [columns_gram]
    exact hb
  rw [show Uᴴ * U - 1 = (Vᴴ * V - 1) + (Uᴴ * U - Vᴴ * V) by abel]
  exact (norm_add_le _ _).trans (add_le_add he ha)

/-- Before amplification the low-weight family and the uncompressed
product map differ by at most 4η in full diamond norm. -/
theorem compressed_difference {η : ℝ} (hη : 0 ≤ η) (ht : tail z (law R) n h ≤ η^2)
    (hw : R.weight^n ≤ 4) :
    finiteDiamondNorm (MatrixMap.of_kraus (compressed R z n h).op (compressed R z n h).op -
      (MatrixMap.of_kraus R.op R.op : Module.End ℂ (Operator D))^n) ≤
        ENNReal.ofReal (4*η) := by
  rw [← retained_map,kraus_power]
  refine (finiteDiamondNorm_le_iff_uniform _ _ _ _ (by positivity)).mpr ?_
  intro r X
  let U := columns (retained R z h (n := n))
  let V := columns (word R.op (n := n))
  have hc : ‖U‖ + ‖V‖ ≤ 4 :=
    (add_le_add (retained_norm R z h hw) (full_norm R hw)).trans_eq (by norm_num)
  exact (discard_error U V X).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (lost_norm R z hη ht) (norm_nonneg _) (by norm_num))
      (Matrix.traceNorm_nonneg _))

end Qatlib.Papers.LindbladSim16.MainResults.Truncation
