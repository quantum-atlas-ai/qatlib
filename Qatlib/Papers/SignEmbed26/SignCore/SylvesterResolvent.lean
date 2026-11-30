/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SignEmbed26.SignCore.SourceSignEmbedding
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Sylvester resolvent

For the triangular embedding `M = [A, C; 0, -B]`, invertibility of the shifted diagonal
blocks gives an exact off-diagonal formula for the resolvent ([WangLiu2026SignEmbedding],
Lemma 4.3, [arXiv v2](https://arxiv.org/html/2604.25333v2#S4.SS2)).
The identity supplies individual resolvent terms before any quadrature error analysis.
-/

public section

namespace Qatlib.Papers.SignEmbed26.SignCore

open Matrix Qatlib.Papers.SignEmbed26.SignCore

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The upper-right block of the Sylvester resolvent is the product of the two diagonal
resolvents with the original coupling between them. -/
theorem sylvester_resolvent_block (A C B : Matrix n n ℂ) (z : ℂ)
    (hA : IsUnit (z • (1 : Matrix n n ℂ) - A))
    (hB : IsUnit (z • (1 : Matrix n n ℂ) + B)) :
    toBlocks₁₂ ((z • 1 - augmented A C B)⁻¹) =
      (z • 1 - A)⁻¹ * C * (z • 1 + B)⁻¹ := by
  let D := z • (1 : Matrix n n ℂ) - A
  let E := z • (1 : Matrix n n ℂ) + B
  have hD : D * D⁻¹ = 1 := mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hA)
  have hE : E * E⁻¹ = 1 := mul_nonsing_inv E ((isUnit_iff_isUnit_det E).mp hB)
  have hblocks : z • 1 - augmented A C B = fromBlocks D (-C) 0 E := by
    ext (i | i) (j | j) <;> simp [augmented, D, E, Matrix.one_apply, sub_neg_eq_add]
  rw [hblocks, inv_eq_right_inv
    (B := fromBlocks D⁻¹ (D⁻¹ * C * E⁻¹) 0 E⁻¹)]
  · simp [D, E]
  · rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
    refine ⟨by simp [hD], ?_, by simp, by simp [hE]⟩
    simp [← Matrix.mul_assoc, hD, neg_mul]

end Qatlib.Papers.SignEmbed26.SignCore
