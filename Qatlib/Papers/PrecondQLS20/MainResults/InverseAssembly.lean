/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.PrecondQLS20.MainResults.Lemma11.SourceLemma11
public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.AncillaErrorLaws

/-!
# Assembling the preconditioned inverse

[TongAnWiebeLin2021], §3.2 and Theorem 13 of [arXiv v2](https://arxiv.org/abs/2008.13295v2).
We bound the normalized preconditioner on Euclidean vectors and assemble the final inverse
from an approximate encoding of the preconditioner inverse and an exact encoding of the
fast inverse. The construction takes the inverse encoding as input. Polynomial approximation,
QSVT synthesis and its oracle complexity are outside the scope of this module.
-/

public section

namespace Qatlib.Papers.PrecondQLS20

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.PrecondQLS20.MainResults
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.EncodingCore

/-- The operator used as input to QSVT expands by at least the normalized Lemma 11
gap and by at most one. The two bounds hold uniformly over Euclidean input vectors. -/
theorem normalized_preconditioner_bounds {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsUnit A.det) (hAB : IsUnit (A + B).det)
    {α β : ℝ} (hα : ‖A⁻¹‖ ≤ α) (hβ : ‖B‖ ≤ β) :
    ∀ x : EuclideanSpace ℂ (Fin n),
      (1 / (1 + ‖(A + B)⁻¹‖ * ‖B‖) / (1 + α * β)) * ‖x‖
        ≤ ‖(1 + α * β)⁻¹ • act (1 + A⁻¹ * B) x‖ ∧
      ‖(1 + α * β)⁻¹ • act (1 + A⁻¹ * B) x‖ ≤ ‖x‖ := by
  have hα0 := (norm_nonneg _).trans hα
  have hβ0 := (norm_nonneg _).trans hβ
  have hpos : 0 < 1 + α * β := by positivity
  have hgap : 0 < 1 + ‖(A + B)⁻¹‖ * ‖B‖ := by positivity
  intro x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  constructor
  · rw [div_eq_mul_inv, mul_comm (1 / (1 + ‖(A + B)⁻¹‖ * ‖B‖)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (lemma11_sigmaMinValue A B hgap (mul_nonsing_inv A hA) (nonsing_inv_mul A hA)
        (mul_nonsing_inv _ hAB) (nonsing_inv_mul _ hAB) x) (inv_nonneg.mpr hpos.le)
  · have hbound : ‖act (1 + A⁻¹ * B) x‖ ≤ (1 + α * β) * ‖x‖ :=
      (lemma11_upper A B x).trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul hα hβ (norm_nonneg _) hα0) 1) (norm_nonneg _))
    calc
      _ ≤ (1 + α * β)⁻¹ * ((1 + α * β) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
      _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- The independent-ancilla product of the inverse-preconditioner encoding and the exact
fast-inverse encoding targets the original inverse. Its scale is `4α/(3σ)` and the permitted
error on the inverse-preconditioner factor is `δ/α`. -/
theorem preconditioned_inverse_block_encoding
    {J K I : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I]
    (j : J) (k : K) (A B : Matrix I I ℂ) (hA : IsUnit A.det)
    (U : Matrix (J × I) (J × I) ℂ) (V : Matrix (K × I) (K × I) ℂ) {α σ δ : ℝ}
    (hU : BlockEncoding (1 + A⁻¹ * B)⁻¹ U (encodingFiber j) (encodingFiber j)
      (4 / (3 * σ)) (δ / α))
    (hV : BlockEncoding A⁻¹ V (encodingFiber k) (encodingFiber k) α 0) :
    BlockEncoding (A + B)⁻¹ (independentLiftLeft U * independentLiftRight V)
      (jointEncodingFiber j k) (jointEncodingFiber j k) (4 * α / (3 * σ)) δ := by
  have hfactor : 1 + A⁻¹ * B = A⁻¹ * (A + B) := by
    rw [mul_add, nonsing_inv_mul A hA]
  have hinv : (1 + A⁻¹ * B)⁻¹ * A⁻¹ = (A + B)⁻¹ := by
    rw [hfactor, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hA,
      Matrix.mul_assoc, mul_nonsing_inv A hA, mul_one]
  have h := independent_ancilla_blockEncoding_product j k _ _ U V _ _ _ _ hU hV
  simpa [hinv, mul_div_cancel₀ _ hV.normalization_pos.ne', div_mul_eq_mul_div] using h

end Qatlib.Papers.PrecondQLS20
