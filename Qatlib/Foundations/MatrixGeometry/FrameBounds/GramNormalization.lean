/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Gram normalization of rectangular frames

The inverse square root of the column Gram acts by zero at eigenvalue zero.
Multiplying a rectangular matrix by this function of its Gram gives a partial
isometry with the same range. Its two Gram products are the orthogonal
projections onto the coefficient support and the original column range.
The construction works over the reals and complexes, including empty index
types. It uses the finite spectral theorem and makes no numerical SVD claim.
-/

@[expose] public section

namespace Qatlib.Foundations.MatrixGeometry.FrameBounds

open Matrix
open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Apply a real scalar function to the eigenvalues of the column Gram. -/
noncomputable def gramFunction (A : Matrix m n 𝕜) (f : ℝ → ℝ) : Matrix n n 𝕜 :=
  (isHermitian_conjTranspose_mul_self A).cfc f

/-- Products of Gram functions correspond to pointwise products. -/
private theorem gramFunction_mul (A : Matrix m n 𝕜) (f g : ℝ → ℝ) :
    gramFunction A f * gramFunction A g = gramFunction A (fun t => f t * g t) := by
  simp only [gramFunction, IsHermitian.cfc]
  rw [← map_mul, diagonal_mul_diagonal]
  simp only [Function.comp_def, RCLike.ofReal_mul]

/-- Real Gram functions are Hermitian. -/
private theorem gramFunction_adjoint (A : Matrix m n 𝕜) (f : ℝ → ℝ) :
    (gramFunction A f)ᴴ = gramFunction A f := by
  rw [← star_eq_conjTranspose]
  simp only [gramFunction, IsHermitian.cfc, ← map_star, star_eq_conjTranspose,
    diagonal_conjTranspose]
  congr 2
  funext i
  simp only [Pi.star_apply, Function.comp_apply, RCLike.star_def, RCLike.conj_ofReal]

/-- Two functions agreeing on the Gram eigenvalues give the same matrix. -/
private theorem gramFunction_congr (A : Matrix m n 𝕜) {f g : ℝ → ℝ}
    (h : ∀ i, f ((isHermitian_conjTranspose_mul_self A).eigenvalues i) =
      g ((isHermitian_conjTranspose_mul_self A).eigenvalues i)) :
    gramFunction A f = gramFunction A g := by
  unfold gramFunction IsHermitian.cfc
  exact congrArg
    (fun d : n → 𝕜 =>
      Unitary.conjStarAlgAut 𝕜 _ (isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
        (diagonal d))
    (funext fun i => congrArg RCLike.ofReal (h i))

/-- The identity function evaluated on the column Gram recovers the Gram. -/
private theorem gramFunction_id (A : Matrix m n 𝕜) :
    gramFunction A id = Aᴴ * A :=
  (isHermitian_conjTranspose_mul_self A).spectral_theorem.symm

/-- The constant-one Gram function is the identity, including in dimension zero. -/
private theorem gramFunction_one (A : Matrix m n 𝕜) :
    gramFunction A (fun _ => 1) = 1 := by
  simp [gramFunction, IsHermitian.cfc, Function.comp_def, -Unitary.conjStarAlgAut_apply]

/-- Subtraction of Gram functions corresponds to pointwise subtraction. -/
private theorem gramFunction_sub (A : Matrix m n 𝕜) (f g : ℝ → ℝ) :
    gramFunction A f - gramFunction A g = gramFunction A (fun t => f t - g t) := by
  simp only [gramFunction, IsHermitian.cfc]
  rw [← map_sub, diagonal_sub]
  simp only [Function.comp_def, RCLike.ofReal_sub]

/-- The operator norm of a Gram function is the sup norm of its values on the spectrum. -/
private theorem gramFunction_norm (A : Matrix m n 𝕜) (f : ℝ → ℝ) :
    ‖gramFunction A f‖ =
      ‖fun i => (f ((isHermitian_conjTranspose_mul_self A).eigenvalues i) : 𝕜)‖ := by
  unfold gramFunction IsHermitian.cfc
  let U := (isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  let D : Matrix n n 𝕜 := diagonal (RCLike.ofReal ∘ f ∘
    (isHermitian_conjTranspose_mul_self A).eigenvalues)
  let V : Matrix n n 𝕜 := U
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self U
  have hnorm : ‖V‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self V
    rw [hV, ← diagonal_one, l2_opNorm_diagonal] at h
    have hs : ‖fun _ : n => (1 : 𝕜)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
      intro i
      simp
    nlinarith [norm_nonneg V]
  have hcontract (X Y Z : Matrix n n 𝕜) (hx : ‖X‖ ≤ 1) (hz : ‖Z‖ ≤ 1) :
      ‖X * Y * Z‖ ≤ ‖Y‖ := by
    calc
      ‖X * Y * Z‖ ≤ ‖X * Y‖ * ‖Z‖ := l2_opNorm_mul _ _
      _ ≤ ‖X * Y‖ := mul_le_of_le_one_right (norm_nonneg _) hz
      _ ≤ ‖X‖ * ‖Y‖ := l2_opNorm_mul _ _
      _ ≤ ‖Y‖ := mul_le_of_le_one_left (norm_nonneg _) hx
  have hd : ‖D‖ = ‖fun i => (f ((isHermitian_conjTranspose_mul_self A).eigenvalues i) : 𝕜)‖ :=
    l2_opNorm_diagonal _
  have hnorm' : ‖Vᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  rw [← hd]
  change ‖Unitary.conjStarAlgAut 𝕜 _ U D‖ = ‖D‖
  rw [Unitary.conjStarAlgAut_apply]
  change ‖V * D * Vᴴ‖ = ‖D‖
  apply le_antisymm (hcontract V D Vᴴ hnorm hnorm')
  calc
    ‖D‖ = ‖Vᴴ * (V * D * Vᴴ) * V‖ := by
      rw [← Matrix.mul_assoc Vᴴ (V * D) Vᴴ, ← Matrix.mul_assoc Vᴴ V D, hV,
        Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one]
    _ ≤ ‖V * D * Vᴴ‖ := hcontract _ _ _ hnorm' hnorm

/-- The reciprocal square root of the column Gram, with the reciprocal of zero set to zero. -/
noncomputable def gramInvSqrt (A : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  gramFunction A (fun t => (Real.sqrt t)⁻¹)

/-- The orthogonal projection onto the span of the positive Gram eigenspaces. -/
noncomputable def gramSupport (A : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  gramFunction A (fun t => if 0 < t then 1 else 0)

/-- The partial isometry obtained by normalizing a matrix on its column Gram support. -/
noncomputable def normalizeFrame (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  A * gramInvSqrt A

/-- The column-range projector obtained from the Gram-normalized frame. -/
noncomputable def frameProjection (A : Matrix m n 𝕜) : Matrix m m 𝕜 :=
  normalizeFrame A * (normalizeFrame A)ᴴ

/-- The Gram support is Hermitian. -/
theorem gramSupport_adjoint (A : Matrix m n 𝕜) : (gramSupport A)ᴴ = gramSupport A :=
  gramFunction_adjoint _ _

/-- The Gram support is idempotent at every rank. -/
theorem gramSupport_mul_self (A : Matrix m n 𝕜) : gramSupport A * gramSupport A = gramSupport A := by
  rw [gramSupport, gramFunction_mul]
  apply gramFunction_congr
  intro i
  split <;> simp_all

/-- Sandwiching the Gram by its inverse square root gives its support projector. -/
private theorem gramInvSqrt_sandwich (A : Matrix m n 𝕜) :
    gramInvSqrt A * (Aᴴ * A) * gramInvSqrt A = gramSupport A := by
  conv_lhs => rw [← gramFunction_id A]
  simp only [gramInvSqrt, gramSupport, gramFunction_mul]
  apply gramFunction_congr
  intro i
  let t := (isHermitian_conjTranspose_mul_self A).eigenvalues i
  change (Real.sqrt t)⁻¹ * t * (Real.sqrt t)⁻¹ = if 0 < t then 1 else 0
  have ht := eigenvalues_conjTranspose_mul_self_nonneg A i
  by_cases h : 0 < t
  · rw [ite_eq_left h]
    have hs : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
    field_simp
    nlinarith [Real.sq_sqrt (le_of_lt h)]
  · have hz : t = 0 := le_antisymm (le_of_not_gt h) ht
    simp [hz]

/-- The column Gram of the normalized frame is the original Gram support. -/
theorem normalizeFrame_gram (A : Matrix m n 𝕜) :
    (normalizeFrame A)ᴴ * normalizeFrame A = gramSupport A := by
  simpa only [normalizeFrame, conjTranspose_mul, gramInvSqrt, gramFunction_adjoint,
    Matrix.mul_assoc]
    using gramInvSqrt_sandwich A

/-- The orthogonal complement of the Gram support is invisible to the original matrix. -/
theorem mul_gramSupport (A : Matrix m n 𝕜) : A * gramSupport A = A := by
  have h : (Aᴴ * A) * gramSupport A = Aᴴ * A := by
    rw [← gramFunction_id A, gramSupport, gramFunction_mul]
    apply gramFunction_congr
    intro i
    let t := (isHermitian_conjTranspose_mul_self A).eigenvalues i
    change t * (if 0 < t then 1 else 0) = t
    by_cases ht : 0 < t
    · simp [ht]
    · have hz : t = 0 :=
        le_antisymm (le_of_not_gt ht) (eigenvalues_conjTranspose_mul_self_nonneg A i)
      simp [hz]
  have hz : Aᴴ * (A * gramSupport A - A) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h, sub_self]
  have hz' : (A * gramSupport A - A)ᴴ * (A * gramSupport A - A) = 0 := by
    rw [conjTranspose_sub, conjTranspose_mul, gramSupport_adjoint, Matrix.sub_mul,
      Matrix.mul_assoc, hz, Matrix.mul_zero, sub_zero]
  have hn := l2_opNorm_conjTranspose_mul_self (A * gramSupport A - A)
  rw [hz', norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn.symm))

/-- The normalized frame is supported on the positive Gram eigenspaces. -/
theorem normalizeFrame_mul_support (A : Matrix m n 𝕜) :
    normalizeFrame A * gramSupport A = normalizeFrame A := by
  have h : gramInvSqrt A * gramSupport A = gramInvSqrt A := by
    simp only [gramInvSqrt, gramSupport, gramFunction_mul]
    apply gramFunction_congr
    intro i
    let t := (isHermitian_conjTranspose_mul_self A).eigenvalues i
    change (Real.sqrt t)⁻¹ * (if 0 < t then 1 else 0) = (Real.sqrt t)⁻¹
    by_cases ht : 0 < t
    · simp [ht]
    · have hz : t = 0 :=
        le_antisymm (le_of_not_gt ht) (eigenvalues_conjTranspose_mul_self_nonneg A i)
      simp [hz]
  simp only [normalizeFrame, Matrix.mul_assoc, h]

/-- The original matrix factors through the normalized frame by the positive Gram square root. -/
theorem normalizeFrame_mul_sqrt (A : Matrix m n 𝕜) :
    normalizeFrame A * cfc Real.sqrt (Aᴴ * A) = A := by
  rw [IsHermitian.cfc_eq (isHermitian_conjTranspose_mul_self A), normalizeFrame,
    Matrix.mul_assoc]
  have h : gramInvSqrt A * gramFunction A Real.sqrt = gramSupport A := by
    simp only [gramInvSqrt, gramSupport, gramFunction_mul]
    apply gramFunction_congr
    intro i
    let t := (isHermitian_conjTranspose_mul_self A).eigenvalues i
    change (Real.sqrt t)⁻¹ * Real.sqrt t = if 0 < t then 1 else 0
    by_cases ht : 0 < t
    · simp [ht, ne_of_gt (Real.sqrt_pos.2 ht)]
    · have hz : t = 0 :=
        le_antisymm (le_of_not_gt ht) (eigenvalues_conjTranspose_mul_self_nonneg A i)
      simp [hz]
  change A * (gramInvSqrt A * gramFunction A Real.sqrt) = A
  rw [h, mul_gramSupport]

/-- The normalized frame spans the same Euclidean subspace as the original frame. -/
theorem normalizeFrame_range (A : Matrix m n 𝕜) :
    LinearMap.range (normalizeFrame A).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rw [normalizeFrame, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · conv_lhs => rw [← normalizeFrame_mul_sqrt A, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _

/-- The normalized frame has operator norm at most one, even at rank zero. -/
theorem norm_normalizeFrame_le_one (A : Matrix m n 𝕜) : ‖normalizeFrame A‖ ≤ 1 := by
  have hs : ‖gramSupport A‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (gramSupport A)
    rw [gramSupport_adjoint, gramSupport_mul_self] at h
    nlinarith [norm_nonneg (gramSupport A)]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (normalizeFrame A)
  rw [normalizeFrame_gram] at h
  nlinarith [norm_nonneg (normalizeFrame A)]

/-- The column-range projection is Hermitian. -/
theorem frameProjection_adjoint (A : Matrix m n 𝕜) :
    (frameProjection A)ᴴ = frameProjection A := by
  simp [frameProjection, conjTranspose_mul]

/-- The column-range projection is idempotent without any full-rank hypothesis. -/
theorem frameProjection_mul_self (A : Matrix m n 𝕜) :
    frameProjection A * frameProjection A = frameProjection A := by
  unfold frameProjection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((normalizeFrame A)ᴴ), normalizeFrame_gram,
    ← Matrix.mul_assoc, normalizeFrame_mul_support]

/-- The column-range projection fixes the normalized frame. -/
theorem frameProjection_mul_normalizeFrame (A : Matrix m n 𝕜) :
    frameProjection A * normalizeFrame A = normalizeFrame A := by
  rw [frameProjection, Matrix.mul_assoc, normalizeFrame_gram, normalizeFrame_mul_support]

/-- The range of the Hermitian projector is exactly the column range of the original frame. -/
theorem frameProjection_range (A : Matrix m n 𝕜) [DecidableEq m] :
    LinearMap.range (frameProjection A).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  rw [← normalizeFrame_range A]
  refine le_antisymm ?_ ?_
  · rw [frameProjection, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · calc
      LinearMap.range (normalizeFrame A).toEuclideanLin =
          LinearMap.range (frameProjection A * normalizeFrame A).toEuclideanLin := by
            rw [frameProjection_mul_normalizeFrame]
      _ ≤ _ := by
        rw [Matrix.toLpLin_mul_same]
        exact LinearMap.range_comp_le_range _ _

/-- The error in using the unnormalized row Gram as a range projection is bounded by
the column Gram defect in the Euclidean operator norm, at every rank. -/
theorem norm_rowGram_sub_projection_le (A : Matrix m n 𝕜) [DecidableEq m] :
    ‖A * Aᴴ - frameProjection A‖ ≤ ‖Aᴴ * A - 1‖ := by
  let Q := normalizeFrame A
  have h₀ : Q * (Aᴴ * A) * Qᴴ = A * Aᴴ := by
    change normalizeFrame A * (Aᴴ * A) * (normalizeFrame A)ᴴ = _
    simp only [normalizeFrame, conjTranspose_mul, gramInvSqrt, gramFunction_adjoint]
    change A * gramInvSqrt A * (Aᴴ * A) * (gramInvSqrt A * Aᴴ) = _
    calc
      _ = A * (gramInvSqrt A * (Aᴴ * A) * gramInvSqrt A) * Aᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [gramInvSqrt_sandwich, mul_gramSupport]
  have h : A * Aᴴ - frameProjection A = Q * (Aᴴ * A - 1) * Qᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h₀]
    rfl
  rw [h]
  have hQ : ‖Q‖ ≤ 1 := norm_normalizeFrame_le_one A
  calc
    ‖Q * (Aᴴ * A - 1) * Qᴴ‖ ≤ ‖Q * (Aᴴ * A - 1)‖ * ‖Qᴴ‖ := l2_opNorm_mul _ _
    _ ≤ ‖Aᴴ * A - 1‖ := by
      rw [l2_opNorm_conjTranspose]
      calc
        ‖Q * (Aᴴ * A - 1)‖ * ‖Q‖ ≤ ‖Q * (Aᴴ * A - 1)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hQ
        _ ≤ ‖Q‖ * ‖Aᴴ * A - 1‖ := l2_opNorm_mul _ _
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hQ

/-- Each Gram eigenvalue differs from one by at most the operator norm of the Gram defect. -/
theorem abs_gramEigenvalue_sub_one_le (A : Matrix m n 𝕜) (i : n) :
    |(isHermitian_conjTranspose_mul_self A).eigenvalues i - 1| ≤ ‖Aᴴ * A - 1‖ := by
  conv_rhs => rw [← gramFunction_id A, ← gramFunction_one A, gramFunction_sub, gramFunction_norm]
  simpa only [RCLike.norm_ofReal, id_eq] using
    (norm_le_pi_norm (fun j => ((id ((isHermitian_conjTranspose_mul_self A).eigenvalues j) -
      1 : ℝ) : 𝕜)) i)

/-- A Gram defect strictly below one makes the normalized frame a full column isometry. -/
theorem normalizeFrame_gram_eq_one (A : Matrix m n 𝕜) (h : ‖Aᴴ * A - 1‖ < 1) :
    (normalizeFrame A)ᴴ * normalizeFrame A = 1 := by
  rw [normalizeFrame_gram, gramSupport, ← gramFunction_one A]
  apply gramFunction_congr
  intro i
  have hi := (abs_le.mp (abs_gramEigenvalue_sub_one_le A i)).1
  have hp : 0 < (isHermitian_conjTranspose_mul_self A).eigenvalues i := by linarith
  simp [hp]

/-- The operator distance to the normalized frame is bounded by the column Gram defect.
This estimate itself needs no smallness or full-rank assumption. -/
theorem norm_sub_normalizeFrame_le (A : Matrix m n 𝕜) :
    ‖A - normalizeFrame A‖ ≤ ‖Aᴴ * A - 1‖ := by
  have h : ‖gramFunction A Real.sqrt - 1‖ ≤ ‖Aᴴ * A - 1‖ := by
    conv_lhs => rw [← gramFunction_one A, gramFunction_sub, gramFunction_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    rw [RCLike.norm_ofReal]
    apply le_trans _ (abs_gramEigenvalue_sub_one_le A i)
    let t := (isHermitian_conjTranspose_mul_self A).eigenvalues i
    change |Real.sqrt t - 1| ≤ |t - 1|
    have ht : 0 ≤ t := eigenvalues_conjTranspose_mul_self_nonneg A i
    calc
      |Real.sqrt t - 1| = |Real.sqrt t - 1| * 1 := (mul_one _).symm
      _ ≤ |Real.sqrt t - 1| * |Real.sqrt t + 1| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_of_nonneg (by positivity)]
        exact le_add_of_nonneg_left (Real.sqrt_nonneg t)
      _ = |t - 1| := by
        rw [← abs_mul]
        congr 1
        nlinarith [Real.sq_sqrt ht]
  calc
    ‖A - normalizeFrame A‖ = ‖normalizeFrame A * (gramFunction A Real.sqrt - 1)‖ := by
      rw [Matrix.mul_sub, Matrix.mul_one, gramFunction, ← IsHermitian.cfc_eq,
        normalizeFrame_mul_sqrt]
    _ ≤ ‖normalizeFrame A‖ * ‖gramFunction A Real.sqrt - 1‖ := l2_opNorm_mul _ _
    _ ≤ ‖gramFunction A Real.sqrt - 1‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (norm_normalizeFrame_le_one A)
    _ ≤ _ := h

/-- The trace norm of a rectangular matrix, the trace of its absolute value
`(Aᴴ * A)^(1/2)`, equivalently the sum of its singular values. -/
noncomputable def frameTraceNorm (A : Matrix m n 𝕜) : ℝ :=
  RCLike.re (cfc Real.sqrt (Aᴴ * A)).trace

/-- The trace norm sums the nonnegative square roots of the column Gram eigenvalues. -/
theorem frameTraceNorm_eq_sum (A : Matrix m n 𝕜) :
    frameTraceNorm A = ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i) := by
  rw [frameTraceNorm, IsHermitian.cfc_eq (isHermitian_conjTranspose_mul_self A),
    IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, trace_diagonal, map_sum]
  simp only [Function.comp_apply, RCLike.ofReal_re]

/-- The trace norm is bounded by the column count times the Euclidean operator norm. -/
theorem frameTraceNorm_le_card_mul_norm (A : Matrix m n 𝕜) :
    frameTraceNorm A ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  rw [frameTraceNorm_eq_sum]
  calc
    _ ≤ ∑ _ : n, ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply (Real.sqrt_le_iff).2
      refine ⟨norm_nonneg _, ?_⟩
      conv_rhs => rw [sq, ← l2_opNorm_conjTranspose_mul_self, ← gramFunction_id A, gramFunction_norm]
      have h := norm_le_pi_norm
        (fun j => ((isHermitian_conjTranspose_mul_self A).eigenvalues j : 𝕜)) i
      simpa only [id_eq, RCLike.norm_ofReal,
        abs_of_nonneg (eigenvalues_conjTranspose_mul_self_nonneg A i)] using h
    _ = _ := by simp

end Qatlib.Foundations.MatrixGeometry.FrameBounds
