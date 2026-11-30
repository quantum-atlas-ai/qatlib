/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import QuantumInfo.ForMathlib.HermitianMat.Schatten

/-!
# Isometric corners of rectangular matrices

Independent isometries on the row and column spaces embed a rectangular matrix into a
larger matrix. The embedding preserves the Euclidean operator norm and spectral sums
whose summand vanishes at zero. Coordinate inclusions give a common square ambient space
for two composable matrices.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Foundations.SchattenDiamond.SchattenNorm

variable {M N K D E : Type} [Fintype M] [Fintype N] [Fintype D] [Fintype E]
  [DecidableEq M] [DecidableEq N] [DecidableEq D] [DecidableEq E]

/-- Embed a matrix as a corner using a row map and the adjoint of a column map. -/
def embed (U : Matrix D M ℂ) (V : Matrix E N ℂ) (A : Matrix M N ℂ) : Matrix D E ℂ :=
  U * A * Vᴴ

/-- The left coordinate inclusion into the common ambient space. -/
def coordM : Matrix (M ⊕ (N ⊕ K)) M ℂ := Matrix.fromRows 1 0

/-- The middle coordinate inclusion into the common ambient space. -/
def coordN : Matrix (M ⊕ (N ⊕ K)) N ℂ :=
  Matrix.fromRows 0 (Matrix.fromRows 1 0)

/-- The right coordinate inclusion into the common ambient space. -/
def coordK [DecidableEq K] : Matrix (M ⊕ (N ⊕ K)) K ℂ :=
  Matrix.fromRows 0 (Matrix.fromRows 0 1)

omit [DecidableEq N] in
/-- The left coordinate inclusion is an isometry. -/
theorem coordM_iso [Fintype K] :
    (coordM (M := M) (N := N) (K := K))ᴴ * coordM (M := M) (N := N) (K := K) = 1 := by
  simp [coordM, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]

omit [DecidableEq M] in
/-- The middle coordinate inclusion is an isometry. -/
theorem coordN_iso [Fintype K] :
    (coordN (M := M) (N := N) (K := K))ᴴ * coordN (M := M) (N := N) (K := K) = 1 := by
  simp [coordN, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]

omit [DecidableEq M] [DecidableEq N] in
/-- The right coordinate inclusion is an isometry. -/
theorem coordK_iso [Fintype K] [DecidableEq K] :
    (coordK (M := M) (N := N) (K := K))ᴴ * coordK (M := M) (N := N) (K := K) = 1 := by
  simp [coordK, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]

omit [DecidableEq M] [DecidableEq D] in
/-- Corner embeddings respect composition when the shared column and row inclusion is isometric. -/
theorem embed_mul [Fintype K] (U : Matrix D M ℂ) (V : Matrix D N ℂ) (W : Matrix D K ℂ)
    (hV : Vᴴ * V = 1) (A : Matrix M N ℂ) (B : Matrix N K ℂ) :
    embed U W (A * B) = embed U V A * embed V W B := by
  simp only [embed, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]

omit [DecidableEq D] in
/-- The Euclidean operator norm of an isometry is at most one, including an empty domain. -/
theorem isometry_norm_le (U : Matrix D M ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h₁ : ‖(1 : Matrix M M ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by simp)
  nlinarith [norm_nonneg U]

/-- Isometric corners preserve the Euclidean operator norm. -/
theorem opnorm_embed (U : Matrix D M ℂ) (V : Matrix E N ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (A : Matrix M N ℂ) :
    ‖embed U V A‖ = ‖A‖ := by
  have hmul {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
      [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
      (L : Matrix X Y ℂ) (B : Matrix Y Z ℂ) (R : Matrix Z W ℂ)
      (hL : ‖L‖ ≤ 1) (hR : ‖R‖ ≤ 1) : ‖L * B * R‖ ≤ ‖B‖ := by
    calc
      _ ≤ ‖L * B‖ * ‖R‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖L‖ * ‖B‖) * ‖R‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖B‖) * 1 := by gcongr
      _ = _ := by simp
  have hu := isometry_norm_le U hU
  have hv := isometry_norm_le V hV
  apply le_antisymm
  · exact hmul U A Vᴴ hu (by simpa only [Matrix.l2_opNorm_conjTranspose] using hv)
  · have he : Uᴴ * embed U V A * V = A := by
      calc
        _ = (Uᴴ * U) * A * (Vᴴ * V) := by simp only [embed, Matrix.mul_assoc]
        _ = A := by simp [hU, hV]
    calc
      ‖A‖ = ‖Uᴴ * embed U V A * V‖ := congrArg norm he.symm
      _ ≤ _ := hmul Uᴴ (embed U V A) V
        (by simpa only [Matrix.l2_opNorm_conjTranspose] using hu) hv

/-- A Hermitian spectral sum is the real trace of the corresponding functional calculus. -/
theorem spectral_sum_eq_trace (G : Matrix N N ℂ) (hG : G.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hG.eigenvalues i) = (Matrix.trace (cfc f G)).re := by
  rw [hG.cfc_eq, Matrix.IsHermitian.cfc]
  simp [Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Adding an isometric corner preserves Hermitian spectral sums for continuous functions
vanishing at zero. -/
theorem spectral_sum_corner (V : Matrix E N ℂ) (hV : Vᴴ * V = 1)
    (G : Matrix N N ℂ) (hG : G.IsHermitian) (f : ℝ → ℝ)
    (hf : Continuous f) (hf0 : f 0 = 0) :
    ∑ i, f ((Matrix.isHermitian_mul_mul_conjTranspose V hG).eigenvalues i) =
      ∑ i, f (hG.eigenvalues i) := by
  let φ : Matrix N N ℂ →⋆ₙₐ[ℝ] Matrix E E ℂ :=
    { toFun := fun A => V * A * Vᴴ
      map_zero' := by simp
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_mul' := by
        intro A B
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
      map_smul' := by intros; simp [Matrix.smul_mul, Matrix.mul_smul]
      map_star' := by intros; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.mul_assoc] }
  have hφ : Continuous φ := by
    change Continuous (fun A : Matrix N N ℂ => V * A * Vᴴ)
    fun_prop
  have hself : IsSelfAdjoint (φ G) := Matrix.isHermitian_mul_mul_conjTranspose V hG
  have h := φ.map_cfcₙ f G hf.continuousOn hf0 hφ hG hself
  rw [cfcₙ_eq_cfc hf.continuousOn hf0, cfcₙ_eq_cfc hf.continuousOn hf0] at h
  change V * cfc f G * Vᴴ = cfc f (V * G * Vᴴ) at h
  rw [spectral_sum_eq_trace, spectral_sum_eq_trace, ← h, Matrix.trace_mul_cycle, hV, one_mul]

end Qatlib.Foundations.SchattenDiamond.SchattenNorm
