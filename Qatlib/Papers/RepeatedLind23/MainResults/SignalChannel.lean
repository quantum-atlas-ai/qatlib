/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.SignalDiscard
public import Qatlib.Papers.RepeatedLind23.MainResults.ExecutionError

@[expose] public section

/-!
# One signal word as a collision channel

No success flag is measured. The workspace of the compiled word and the
bath qubit are both discarded after each application.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Signal

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.RepeatedLind23.MainResults.Execution
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

variable {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- Clean columns of a unitary acting on the joint input and its workspace. -/
abbrev Columns (J : Type) (D : ℕ) :=
  Matrix (Host (J × (Fin D × Fin 2))) (Fin D × Fin 2) ℂ

theorem unitary_iso {I : Type} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ) : IsIsometry U := by
  simpa only [IsIsometry, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hu)

/-- The unconditional raw channel resulting from the actual clean columns. -/
def channel (K : Columns J D) (B : Operator 2) (X : Operator D) :=
  (discard (K * (X ⊗ₖ B) * Kᴴ)).traceRight

theorem channel_contraction {K : Columns J D} (hk : IsIsometry K)
    {B : Operator 2} (hb : IsDensityOperator B) (X : Operator D) :
    (channel K B X).traceNorm ≤ X.traceNorm := by
  refine (Collision.discard_le _).trans ((discard_le _).trans ?_)
  rw [sandwich hk hk]
  exact Collision.append_le hb X

omit [DecidableEq J] in
theorem channel_difference (K : Columns J D) (B : Operator 2) (X Y : Operator D) :
    channel K B X - channel K B Y = channel K B (X-Y) := by
  have hs : (X-Y) ⊗ₖ B = X ⊗ₖ B - Y ⊗ₖ B := by ext i j; simp [sub_mul]
  simp only [channel, hs, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.traceRight_sub, discard_sub]

theorem ideal (z : J) (U : Joint D) (B : Operator 2) (X : Operator D) :
    channel (initial (I := Fin D × Fin 2) z * U) B X = riStepMap U B X := by
  rw [channel, Matrix.conjTranspose_mul, Matrix.mul_assoc _ U, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (U * _) Uᴴ, discard_clean]
  rfl

/-- The bath precision and the clean-column precision enter independently. -/
theorem channel_error {K : Columns J D} (hk : IsIsometry K)
    {U : Joint D} (hu : U ∈ Matrix.unitaryGroup _ ℂ) (z : J)
    {p q η : ℝ} (hq : 0 ≤ q ∧ q ≤ 1)
    (he : ‖K - initial (I := Fin D × Fin 2) z * U‖ ≤ η) (X : Operator D) :
    (riStepMap U (Thermal.state p) X - channel K (Thermal.state q) X).traceNorm ≤
      (2 * |p-q| + 2 * η) * X.traceNorm := by
  rw [← sub_add_sub_cancel _ (riStepMap U (Thermal.state q) X) _, add_mul]
  refine (Matrix.traceNorm_add_le _ _).trans (add_le_add (bath_error hu _ _ _) ?_)
  rw [← ideal z, channel, channel, ← Matrix.traceRight_sub, discard_sub]
  refine (Collision.discard_le _).trans ((discard_le _).trans ?_)
  rw [norm_sub_rev] at he
  refine (lift_error (IsIsometry.mul (initial_isometry z) (unitary_iso hu)) hk he _).trans ?_
  exact mul_le_mul_of_nonneg_left (Collision.append_le (Thermal.state_density hq.1 hq.2) _)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans he))

end Qatlib.Papers.RepeatedLind23.MainResults.Signal
