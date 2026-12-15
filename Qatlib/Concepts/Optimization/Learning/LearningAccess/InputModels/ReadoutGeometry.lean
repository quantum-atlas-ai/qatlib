/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Optimization.Learning.LearningAccess.InputModels.CoherentAccess
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geometry of learning readouts

Norms and phase-specified states reconstruct the vectors used in centroid
distances. Norms alone discard orientation, and normalized rays alone discard
scale.

For the complex PCA access model of [Tang2021], Theorem 6, tracing out the row
register of the coefficient state yields the transpose of the conjugate Gram
matrix. Preparing conjugated coefficients yields the intended Gram matrix.
These are identities for specified input amplitudes. They supply no physical
conjugation operation on an unknown state.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix

namespace Qatlib.Concepts.LearningAccess.InputModels

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The mean of a nonempty finite dataset in the original Euclidean scale. -/
def centroid (data : I → EuclideanSpace ℂ J) : EuclideanSpace ℂ J :=
  ((Fintype.card I : ℂ)⁻¹) • ∑ i, data i

/-- The separately supplied norms and phased states recover the unnormalized centroid distance. -/
theorem centroid_distance_from_access (q : EuclideanSpace ℂ J)
    (data : I → EuclideanSpace ℂ J) (nq : NormAccess q)
    (nr : ∀ i, NormAccess (data i)) :
    ‖(nq.queryNorm : ℂ) • amplitudeState q -
      centroid (fun i => ((nr i).queryNorm : ℂ) • amplitudeState (data i))‖ ^ 2 =
      ‖q - centroid data‖ ^ 2 := by
  have hn (i : I) : (nr i).queryNorm = ‖data i‖ := (nr i).queryNorm_eq
  simp only [nq.queryNorm_eq, hn, smul_amplitude_state]

/-- The actual clean oracle columns and their supplied norms recover the centroid distance. -/
theorem centroid_distance_from_prepared_columns [DecidableEq I] [DecidableEq J]
    {rowBlank : I} {dataBlank : J} {q : EuclideanSpace ℂ J} {data : I → EuclideanSpace ℂ J}
    (p : CentroidAccess rowBlank dataBlank q data) :
    ‖(p.queryNorm.queryNorm : ℂ) • p.queryState.preparedState -
      centroid (fun i => ((p.rowNorms i).queryNorm : ℂ) • (p.rows.row i).preparedState)‖ ^ 2 =
      ‖q - centroid data‖ ^ 2 := by
  simp only [prepared_state_eq]
  exact centroid_distance_from_access q data p.queryNorm p.rowNorms

/-- Positive rescaling leaves the amplitude vector unchanged and therefore loses scale. -/
theorem amplitude_state_pos_smul (q : EuclideanSpace ℂ J) (r : ℝ) (hr : 0 < r) :
    amplitudeState ((r : ℂ) • q) = amplitudeState q := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [amplitudeState, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.ofReal_mul, _root_.mul_inv_rev, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hr', mul_one]

/-- A single copy's density matrix is the rank-one outer product of its amplitudes. -/
def pureOutputMatrix (ψ : EuclideanSpace ℂ J) : Matrix J J ℂ :=
  Matrix.vecMulVec (fun j => ψ j) (fun j => conj (ψ j))

/-- The trace-norm error of unit-vector quantum outputs is at most twice their Euclidean error,
with the same constant in every finite dimension. -/
theorem pure_output_trace_error [DecidableEq J] :
    ∀ ψ φ : EuclideanSpace ℂ J, ‖ψ‖ = 1 → ‖φ‖ = 1 →
      (pureOutputMatrix ψ - pureOutputMatrix φ).traceNorm ≤ 2 * ‖ψ - φ‖ := by
  intro ψ φ hψ hφ
  have rankOne (u v : EuclideanSpace ℂ J) :
      (Matrix.vecMulVec (fun j => u j) (fun j => conj (v j))).traceNorm = ‖u‖ * ‖v‖ := by
    rw [show (fun j => conj (v j)) = star (fun j => v j) from rfl,
      Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_rankOne_eq]
    simp_rw [← Complex.sq_norm, ← EuclideanSpace.norm_sq_eq, ← mul_pow]
    exact Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have split : pureOutputMatrix ψ - pureOutputMatrix φ =
      Matrix.vecMulVec (fun j => (ψ - φ) j) (fun j => conj (ψ j)) +
        Matrix.vecMulVec (fun j => φ j) (fun j => conj ((ψ - φ) j)) := by
    ext i j
    simp only [pureOutputMatrix, Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.add_apply,
      PiLp.sub_apply, map_sub]
    ring
  rw [split]
  exact (Matrix.traceNorm_add_le _ _).trans (by
    simp only [rankOne, hψ, hφ, mul_one, one_mul, two_mul, le_refl])

/-- Flatten a matrix into the row and column registers with its original complex entries. -/
def coefficientVector (A : Matrix I J ℂ) : EuclideanSpace ℂ (I × J) :=
  (WithLp.equiv 2 _).symm (fun ij => A ij.1 ij.2)

/-- The state on columns after discarding the row register of the normalized coefficient state. -/
def columnDensity (A : Matrix I J ℂ) : Matrix J J ℂ :=
  (pureOutputMatrix (amplitudeState (coefficientVector A))).traceLeft

/-- A nonzero coefficient vector gives a positive semidefinite, trace-one column state. -/
theorem column_density_normalized (A : Matrix I J ℂ)
    (hA : coefficientVector A ≠ 0) :
    (columnDensity A).PosSemidef ∧ (columnDensity A).trace = 1 := by
  classical
  let ψ := amplitudeState (coefficientVector A)
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star (fun k => ψ k)).traceLeft, ?_⟩
  rw [columnDensity, Matrix.traceLeft_trace, pureOutputMatrix, Matrix.trace_vecMulVec]
  change (∑ k, ψ k * conj (ψ k)) = 1
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
  rw [← EuclideanSpace.norm_sq_eq, norm_amplitude_state _ hA]
  norm_num

/-- Tracing out the row register of the usual coefficient state gives the transposed Gram
matrix divided by squared Frobenius norm. -/
theorem column_density_eq_transpose_gram (A : Matrix I J ℂ) :
    columnDensity A = ((‖coefficientVector A‖ : ℂ)⁻¹ ^ 2) • (Aᴴ * A)ᵀ := by
  ext j k
  have hr : conj ((‖coefficientVector A‖ : ℂ)⁻¹) =
      (‖coefficientVector A‖ : ℂ)⁻¹ := by simp
  have hcoeff (p : I × J) : coefficientVector A p = A p.1 p.2 := rfl
  simp only [columnDensity, Matrix.traceLeft, pureOutputMatrix, Matrix.of_apply,
    Matrix.vecMulVec_apply, amplitudeState, PiLp.smul_apply, smul_eq_mul, map_mul, hr,
    Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    hcoeff]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [starRingEnd_apply]; ring

/-- Preparing conjugated coefficients yields the usual complex Gram orientation. -/
theorem column_density_conjugate_eq_gram (A : Matrix I J ℂ) :
    columnDensity (A.map conj) = ((‖coefficientVector A‖ : ℂ)⁻¹ ^ 2) • (Aᴴ * A) := by
  have hn : ‖coefficientVector (A.map conj)‖ = ‖coefficientVector A‖ := by
    simp only [EuclideanSpace.norm_eq, coefficientVector, Matrix.map_apply, WithLp.equiv_symm_apply,
      Complex.norm_conj]
  rw [column_density_eq_transpose_gram, hn]
  congr 1
  ext j k
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, starRingEnd_apply, star_star]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Qatlib.Concepts.LearningAccess.InputModels
