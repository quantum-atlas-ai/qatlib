/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.FrameBounds.GramNormalization
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# Orthogonal projection splits and bounds for block matrices

Two orthogonal projectors on the input and output spaces split a rectangular
matrix into three Frobenius-orthogonal terms. The projectors may have any rank,
including zero. Vertical and horizontal concatenations satisfy uniform
Euclidean operator norm bounds, and vertical concatenation also has a trace
norm bound.
-/

@[expose] public section

namespace Qatlib.Foundations.MatrixGeometry.FrameBounds

open Matrix

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- The squared Frobenius norm is the real trace of the column Gram. -/
theorem frobenius_sq_eq_re_trace_gram (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [trace, diag, mul_apply, conjTranspose_apply, map_sum, RCLike.star_def,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, Real.rpow_two]
  rw [Finset.sum_comm]

/-- A zero Frobenius cross term gives Pythagoras for the sum of two rectangular matrices. -/
theorem frobenius_sq_add_of_trace_zero (X Y : Matrix m n 𝕜)
    (h : (Xᴴ * Y).trace = 0) : ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have h' : (Yᴴ * X).trace = 0 := by
    have hstar := congrArg (fun z : 𝕜 => star z) h
    change star (Xᴴ * Y).trace = star (0 : 𝕜) at hstar
    rw [← trace_conjTranspose] at hstar
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, star_zero] using hstar
  simp only [frobenius_sq_eq_re_trace_gram, conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    trace_add, map_add, h, h', zero_add, add_zero]

variable [DecidableEq m] [DecidableEq n]

/-- Splitting first by the input projector and then by the output projector on the
complementary input gives three terms with pairwise zero Frobenius inner product. -/
theorem projection_split (Z : Matrix m n 𝕜) (P : Matrix n n 𝕜) (Q : Matrix m m 𝕜)
    (hP : Pᴴ = P) (hPi : P * P = P) (hQ : Qᴴ = Q) (hQi : Q * Q = Q) :
    let X := Z * P
    let Y := Q * Z * (1 - P)
    let W := (1 - Q) * Z * (1 - P)
    X + Y + W = Z ∧ (Xᴴ * Y).trace = 0 ∧ (Xᴴ * W).trace = 0 ∧ (Yᴴ * W).trace = 0 := by
  dsimp
  have hp : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
  have hq : Q * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hQi, sub_self]
  have hsum : Q + (1 - Q) = 1 := by abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_assoc, ← Matrix.add_mul, ← Matrix.add_mul, hsum, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one]
    abel
  · rw [conjTranspose_mul, hP, Matrix.mul_assoc, ← Matrix.mul_assoc (Zᴴ),
      trace_mul_comm P, Matrix.mul_assoc, hp, Matrix.mul_zero, trace_zero]
  · rw [conjTranspose_mul, hP, Matrix.mul_assoc, ← Matrix.mul_assoc (Zᴴ),
      trace_mul_comm P, Matrix.mul_assoc, hp, Matrix.mul_zero, trace_zero]
  · simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hQ, hP]
    have h : (1 - P) * (Zᴴ * Q) * ((1 - Q) * Z * (1 - P)) =
        (1 - P) * Zᴴ * (Q * (1 - Q)) * Z * (1 - P) := by simp only [Matrix.mul_assoc]
    rw [h, hq]
    simp

/-- The projection split preserves Frobenius energy as the sum of the three squared norms. -/
theorem frobenius_sq_projection_split (Z : Matrix m n 𝕜) (P : Matrix n n 𝕜)
    (Q : Matrix m m 𝕜) (hP : Pᴴ = P) (hPi : P * P = P) (hQ : Qᴴ = Q) (hQi : Q * Q = Q) :
    ‖Z‖ ^ 2 = ‖Z * P‖ ^ 2 + ‖Q * Z * (1 - P)‖ ^ 2 + ‖(1 - Q) * Z * (1 - P)‖ ^ 2 := by
  obtain ⟨he, hxy, hxw, hyw⟩ := projection_split Z P Q hP hPi hQ hQi
  conv_lhs => rw [← he]
  rw [frobenius_sq_add_of_trace_zero _ _ (by
    rw [conjTranspose_add, Matrix.add_mul, trace_add, hxw, hyw, add_zero]),
    frobenius_sq_add_of_trace_zero _ _ hxy]

end Frobenius

section Operator

open scoped Matrix.Norms.L2Operator
variable [DecidableEq n]

/-- Vertical concatenation adds the column Grams, so its squared Euclidean operator norm
is at most the sum of the squared norms of the two row blocks. -/
theorem sq_norm_fromRows_le (A : Matrix m n 𝕜) (B : Matrix p n 𝕜) :
    ‖fromRows A B‖ ^ 2 ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [sq, ← l2_opNorm_conjTranspose_mul_self,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  exact norm_add_le _ _

/-- The Euclidean operator norm of a row stack is bounded by the root sum of squared
block bounds, with both bounds fixed independently of the input vector. -/
theorem norm_fromRows_le (A : Matrix m n 𝕜) (B : Matrix p n 𝕜)
    {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖fromRows A B‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have h := sq_norm_fromRows_le A B
  have hs : ‖fromRows A B‖ ^ 2 ≤ a ^ 2 + b ^ 2 :=
    h.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (pow_le_pow_left₀ (norm_nonneg _) hb 2))
  simpa only [Real.sqrt_sq (norm_nonneg (fromRows A B))] using Real.sqrt_le_sqrt hs

/-- The same root sum of squares bound holds for horizontal concatenation. -/
theorem norm_fromCols_le [DecidableEq m] [DecidableEq p]
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) {a b : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖fromCols A B‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have h := norm_fromRows_le Aᴴ Bᴴ (by simpa only [l2_opNorm_conjTranspose] using ha)
    (by simpa only [l2_opNorm_conjTranspose] using hb)
  rw [← l2_opNorm_conjTranspose (fromRows Aᴴ Bᴴ)] at h
  simpa only [conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_conjTranspose] using h

/-- A row stack has trace norm at most the common column count times the joint
operator bound. Empty row or column index types are allowed. -/
theorem frameTraceNorm_fromRows_le (A : Matrix m n 𝕜) (B : Matrix p n 𝕜)
    {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    frameTraceNorm (fromRows A B) ≤ (Fintype.card n : ℝ) * Real.sqrt (a ^ 2 + b ^ 2) :=
  (frameTraceNorm_le_card_mul_norm _).trans
    (mul_le_mul_of_nonneg_left (norm_fromRows_le A B ha hb) (Nat.cast_nonneg _))

end Operator

end Qatlib.Foundations.MatrixGeometry.FrameBounds
