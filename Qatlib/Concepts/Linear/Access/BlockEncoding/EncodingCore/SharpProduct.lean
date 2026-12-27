/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

/-!
# Sharp product errors for approximate block encodings

A normalization bounds the norm of the encoded block. The target operator may be
larger by the approximation error. When multiplying encodings on independent ancillas,
the distinction can change the required error budget.

* `target_norm_le` bounds the norm of a rectangular target by its scale plus its error.
* `product_error_of_norm_le` removes the mixed term when the right target has norm at
  most its scale, as used in the proof of [GilyenSuLowWiebe2019], Lemma 53.
* `product_error_sharp` shows that the bound in `independent_ancilla_blockEncoding_product`
  is attained for every choice of positive scales and nonnegative errors.

## References

* [Gilyén et al., 2019][GilyenSuLowWiebe2019]
-/

open Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.OperatorErrors.OperatorError
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Concepts.BlockEncoding.EncodingCore

variable {J K I : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]

/-- Any target between isometric frames has operator norm at most the scale plus
the error of its approximate block encoding. -/
theorem target_norm_le {A : Matrix K I ℂ} {U : Matrix J J ℂ}
    {L : Matrix J K ℂ} {R : Matrix J I ℂ} {α ε : ℝ} (h : BlockEncoding A U L R α ε) :
    ‖A‖ ≤ α + ε := by
  have hb : ‖α • compress L U R‖ ≤ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.normalization_pos]
    exact (mul_le_mul_of_nonneg_left
      (l2_norm_compress_le_one h.left_isometry h.unitary h.right_isometry)
      h.normalization_pos.le).trans_eq (mul_one α)
  calc
    _ = ‖α • compress L U R + (A - α • compress L U R)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hb h.error_le)

/-- A right target of norm at most its normalization suffices for the product error
in Lemma 53. The two isometries initialize separate ancillas in basis states. -/
theorem product_error_of_norm_le (j : J) (k : K) (A B : Matrix I I ℂ)
    (U : Matrix (J × I) (J × I) ℂ) (V : Matrix (K × I) (K × I) ℂ) {α β δ ε : ℝ}
    (hU : BlockEncoding A U (encodingFiber j) (encodingFiber j) α δ)
    (hV : BlockEncoding B V (encodingFiber k) (encodingFiber k) β ε) (hB : ‖B‖ ≤ β) :
    BlockEncoding (A * B) (independentLiftLeft U * independentLiftRight V)
      (jointEncodingFiber j k) (jointEncodingFiber j k) (α * β) (α * ε + β * δ) := by
  have h := independent_ancilla_blockEncoding_product j k A B U V α β δ ε hU hV
  refine ⟨h.unitary, h.left_isometry, h.right_isometry, h.normalization_pos,
    add_nonneg (mul_nonneg hU.normalization_pos.le hV.error_nonneg)
      (mul_nonneg hV.normalization_pos.le hU.error_nonneg), ?_⟩
  let C := compress (encodingFiber j) U (encodingFiber j)
  let D := compress (encodingFiber k) V (encodingFiber k)
  have hc : ‖α • C‖ ≤ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hU.normalization_pos]
    exact (mul_le_mul_of_nonneg_left
      (l2_norm_compress_le_one hU.left_isometry hU.unitary hU.right_isometry)
      hU.normalization_pos.le).trans_eq (mul_one α)
  have he : (α * β) • (C * D) = (α • C) * (β • D) := by
    rw [mul_smul, smul_mul_assoc, mul_smul_comm]
  rw [(independent_ancilla_lift_laws j k U V).2.2.2.2, he]
  calc
    _ ≤ ‖A - α • C‖ * ‖B‖ + ‖α • C‖ * ‖B - β • D‖ :=
      l2_norm_mul_sub_mul_le A B (α • C) (β • D)
    _ ≤ δ * β + α * ε :=
      add_le_add (mul_le_mul hU.error_le hB (norm_nonneg _) hU.error_nonneg)
        (mul_le_mul hc hV.error_le (norm_nonneg _) hU.normalization_pos.le)
    _ = _ := by ring

private theorem compress_identity (j : J) :
    compress (encodingFiber (I := I) j) 1 (encodingFiber j) = 1 := by
  rw [compress, Matrix.mul_one]
  exact encodingFiber_isIsometry j

variable [Nonempty I]

private theorem identity_encoding (j : J) {α δ : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) :
    BlockEncoding ((α + δ) • (1 : Matrix I I ℂ)) 1
      (encodingFiber j) (encodingFiber j) α δ := by
  refine ⟨(Matrix.unitaryGroup _ _).one_mem, encodingFiber_isIsometry _,
    encodingFiber_isIsometry _, hα, hδ, ?_⟩
  rw [compress_identity, ← sub_smul, add_sub_cancel_left, norm_smul, norm_one,
    mul_one, Real.norm_eq_abs, abs_of_nonneg hδ]

/-- For every pair of positive scales and nonnegative errors, identity encodings of
scaled identities attain the mixed-term bound on any nonempty data register.
The equivalence characterizes all valid error budgets for the lifted product. -/
theorem product_error_sharp (j : J) (k : K) {α β δ ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    let A := (α + δ) • (1 : Matrix I I ℂ)
    let B := (β + ε) • (1 : Matrix I I ℂ)
    BlockEncoding A 1 (encodingFiber j) (encodingFiber j) α δ ∧
    BlockEncoding B 1 (encodingFiber k) (encodingFiber k) β ε ∧
    ∀ r : ℝ, BlockEncoding (A * B) (independentLiftLeft (1 : Matrix (J × I) (J × I) ℂ) *
      independentLiftRight (1 : Matrix (K × I) (K × I) ℂ))
      (jointEncodingFiber j k) (jointEncodingFiber j k) (α * β) r ↔
      β * δ + α * ε + δ * ε ≤ r := by
  intro A B
  have u := identity_encoding (I := I) j hα hδ
  have v := identity_encoding (I := I) k hβ hε
  refine ⟨u, v, fun r => ⟨fun hr => ?_, fun h =>
    (independent_ancilla_blockEncoding_product j k A B 1 1 α β δ ε u v).mono h⟩⟩
  have he := hr.error_le
  have hs : (α + δ) * (β + ε) - α * β = β * δ + α * ε + δ * ε := by ring
  have hnon : 0 ≤ β * δ + α * ε + δ * ε := by positivity
  dsimp only [A, B] at he
  rw [(independent_ancilla_lift_laws j k 1 1).2.2.2.2, compress_identity, compress_identity,
    Matrix.mul_one, smul_mul_assoc, mul_smul_comm, Matrix.mul_one, ← mul_smul, ← sub_smul, hs,
    norm_smul, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hnon] at he
  exact he

end Qatlib.Concepts.BlockEncoding.EncodingCore
