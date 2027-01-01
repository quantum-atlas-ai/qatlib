/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.PhyslibBridge

@[expose] public section

/-!
# Aligning two fixed purifications on the actual local register

For Equation (31) of arXiv:1901.07653v3, rows index the region outside
the update and columns the region on which a unitary may act. The row
Grams are the two reduced states. The optimizing unitary acts on the
original column space even when there are far fewer columns than rows.
The square embedding below is used only in a trace-norm identity.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QImagTime19.MainResults.FixedPurification

open Matrix
open scoped ComplexOrder MatrixOrder
open Qatlib.Concepts.MixedFidelity.FidelityMetric

variable {E D : Type*} [Fintype E] [Fintype D]

/-- Transposing and conjugating preserves the trace norm of a rectangular
amplitude matrix. Zero padding adds no nonzero singular values. -/
theorem adjoint_norm (X : Matrix E D ℂ) : Xᴴ.traceNorm = X.traceNorm := by
  classical
  let i : Matrix (E ⊕ D) E ℂ := (1 : Matrix (E ⊕ D) (E ⊕ D) ℂ).submatrix id Sum.inl
  let j : Matrix (E ⊕ D) D ℂ := (1 : Matrix (E ⊕ D) (E ⊕ D) ℂ).submatrix id Sum.inr
  have hi : i.Isometry := Matrix.submatrix_one_id_right_isometry Sum.inl_injective
  have hj : j.Isometry := Matrix.submatrix_one_id_right_isometry Sum.inr_injective
  have h := Matrix.traceNorm_conjTranspose (i * X * jᴴ)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, Matrix.traceNorm_isometry_right hi, Matrix.traceNorm_isometry_left hj,
    Matrix.traceNorm_isometry_right hj, Matrix.traceNorm_isometry_left hi] at h

variable [DecidableEq E]

private theorem transfer {I : Type*} [Fintype I] (X : Matrix E D ℂ) (Y : Matrix E I ℂ) :
    (Xᴴ * Y).traceNorm = (CFC.sqrt (X * Xᴴ) * Y).traceNorm := by
  let R := CFC.sqrt (X * Xᴴ)
  have hr : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hs : R * R = X * Xᴴ :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_self_mul_conjTranspose X).nonneg
  have he : (Xᴴ * Y)ᴴ * (Xᴴ * Y) = (R * Y)ᴴ * (R * Y) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc Yᴴ R R, hs, Matrix.mul_assoc Yᴴ X Xᴴ]
  unfold Matrix.traceNorm
  rw [he]

/-- The cross Gram on the small register has the same trace norm as the
product of the two positive square roots on the outside register. -/
theorem gram_identity (X Y : Matrix E D ℂ) :
    (Xᴴ * Y).traceNorm = (CFC.sqrt (Y * Yᴴ) * CFC.sqrt (X * Xᴴ)).traceNorm := by
  have hr : (CFC.sqrt (X * Xᴴ))ᴴ = CFC.sqrt (X * Xᴴ) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  rw [transfer X Y, ← adjoint_norm, Matrix.conjTranspose_mul, hr, transfer]

/-- A normalized amplitude matrix gives a physical state on its rows. -/
def outside (X : Matrix E D ℂ) (hx : (X * Xᴴ).trace = 1) : MState E where
  M := ⟨X * Xᴴ, Matrix.isHermitian_mul_conjTranspose_self X⟩
  nonneg := HermitianMat.zero_le_iff.mpr (Matrix.posSemidef_self_mul_conjTranspose X)
  tr := by
    change (X * Xᴴ).trace.re = 1
    rw [hx, Complex.one_re]

variable [eqD : DecidableEq D]

/-- Exact optimum over the fixed column space, with no size inequality
and no change of either purification. -/
theorem optimum (X Y : Matrix E D ℂ) (hx : (X * Xᴴ).trace = 1) (hy : (Y * Yᴴ).trace = 1) :
    IsGreatest {t : ℝ | ∃ V : Matrix.unitaryGroup D ℂ,
      (Xᴴ * (Y * V.val)).trace.re = t}
      (MState.fidelity (outside X hx) (outside Y hy)) := by
  have hv : MState.fidelity (outside X hx) (outside Y hy) = (Xᴴ * Y).traceNorm := by
    rw [MState.fidelity_eq_traceNorm_sqrt_mul_sqrt, mstate_sqrt_mat, mstate_sqrt_mat,
      gram_identity]
    rfl
  rw [hv]
  have he (V : Matrix.unitaryGroup D ℂ) :
      (Xᴴ * (Y * V.val)).trace = (V.val * (Xᴴ * Y)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [he]
  rw [show eqD = (fun a b => Classical.propDecidable (a = b) : DecidableEq D) from
    Subsingleton.elim _ _]
  exact Matrix.traceNorm_eq_max_re_tr_U (Xᴴ * Y)

/-- There is a single local unitary for which the squared vector
distance of the two pure states is at most the full trace norm of
the difference of the outside marginals. -/
theorem align (X Y : Matrix E D ℂ) (hx : (X * Xᴴ).trace = 1) (hy : (Y * Yᴴ).trace = 1) :
    ∃ V : Matrix.unitaryGroup D ℂ, 2 - 2 * (Xᴴ * (Y * V.val)).trace.re ≤
      (X * Xᴴ - Y * Yᴴ).traceNorm := by
  obtain ⟨V,hV⟩ := (optimum X Y hx hy).1
  have h := one_sub_fidelity_le_trDistance (outside X hx) (outside Y hy)
  change 1 - _ ≤ (1 / 2 : ℝ) * (X * Xᴴ - Y * Yᴴ).traceNorm at h
  refine ⟨V, ?_⟩
  rw [hV]
  linarith

end Qatlib.Papers.QImagTime19.MainResults.FixedPurification
