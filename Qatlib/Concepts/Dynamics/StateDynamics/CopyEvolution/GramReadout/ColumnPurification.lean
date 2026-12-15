/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.StateDynamics.CopyEvolution.GramReadout
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

/-!
# Purifying the normalized Gram matrix of complex columns

A nonzero rectangular data matrix determines a unit vector on the label and feature
registers. The amplitudes are conjugated so that discarding the feature register yields the
conventional adjoint-product Gram matrix. Individual columns may vanish. These identities
describe the state to prepare and its marginal, with no assumption of a data-loading oracle.
-/

@[expose] public section

namespace Qatlib.Concepts.CopyEvolution.GramReadout

open Matrix
open Qatlib.Concepts.CopyEvolution.GramReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open scoped ComplexOrder

variable {r d : ℕ}

/-- The unnormalized joint amplitudes of a complex column matrix, conjugated in the
label-first register convention. -/
def conjugateColumnAmplitudes (A : Matrix (Fin d) (Fin r) ℂ) :
    QState (Fin r × Fin d) :=
  fun p => star (A p.2 p.1)

/-- The Euclidean norm of all column amplitudes, equivalently the Frobenius norm of the data. -/
noncomputable def columnNorm (A : Matrix (Fin d) (Fin r) ℂ) : ℝ :=
  ‖toEuclidean_fromVec (conjugateColumnAmplitudes A)‖

/-- The conjugated column amplitudes divided by their joint Euclidean norm. -/
noncomputable def normalizedColumnState (A : Matrix (Fin d) (Fin r) ℂ) :
    QState (Fin r × Fin d) :=
  ((columnNorm A : ℂ)⁻¹) • conjugateColumnAmplitudes A

/-- The conventional column Gram matrix divided by the squared joint Euclidean norm. -/
noncomputable def columnGramDensity (A : Matrix (Fin d) (Fin r) ℂ) : Operator r :=
  (((columnNorm A : ℂ)⁻¹) ^ 2) • (Aᴴ * A)

/-- A nonzero data matrix has strictly positive joint Euclidean norm. -/
theorem column_norm_pos (A : Matrix (Fin d) (Fin r) ℂ) (hA : A ≠ 0) :
    0 < columnNorm A := by
  apply norm_pos_iff.mpr
  intro h
  apply hA
  ext x i
  have hz := congrArg (fun v : EuclideanSpace ℂ (Fin r × Fin d) => v (i, x)) h
  simpa [conjugateColumnAmplitudes] using hz

/-- The trace of the unscaled adjoint product is the squared joint Euclidean norm. -/
theorem trace_gram_eq_column_norm_sq (A : Matrix (Fin d) (Fin r) ℂ) :
    (Aᴴ * A).trace = ((columnNorm A ^ 2 : ℝ) : ℂ) := by
  rw [columnNorm, norm_toEuclidean_fromVec_sq, Fintype.sum_prod_type, Complex.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [conjugateColumnAmplitudes, norm_star, ← Complex.normSq_eq_norm_sq,
    RCLike.star_def, Complex.normSq_eq_conj_mul_self]

/-- The preparation amplitudes are a Euclidean unit vector whenever the data are nonzero. -/
theorem normalized_column_state (A : Matrix (Fin d) (Fin r) ℂ) (hA : A ≠ 0) :
    ‖toEuclidean_fromVec (normalizedColumnState A)‖ = 1 := by
  change ‖((columnNorm A : ℂ)⁻¹) • toEuclidean_fromVec (conjugateColumnAmplitudes A)‖ = 1
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (column_norm_pos A hA).le]
  exact inv_mul_cancel₀ (column_norm_pos A hA).ne'

/-- Tracing out the feature register of the conjugated preparation produces the normalized
conventional Gram matrix. The matrix identity also holds for zero data. -/
theorem partial_trace_column_state (A : Matrix (Fin d) (Fin r) ℂ) :
    PartialTrace (outerProduct (normalizedColumnState A)) = columnGramDensity A := by
  ext i j
  simp only [PartialTrace, outerProduct_apply, normalizedColumnState, columnGramDensity,
    conjugateColumnAmplitudes, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal,
    Complex.conj_conj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Nonzero complex columns give a positive semidefinite, trace-one Gram matrix. -/
theorem column_gram_is_density (A : Matrix (Fin d) (Fin r) ℂ) (hA : A ≠ 0) :
    IsDensityOperator (columnGramDensity A) := by
  rw [← partial_trace_column_state]
  have h := outerProduct_density ((normalized_iff_norm_toEuclidean_fromVec _).mpr
    (normalized_column_state A hA))
  exact isDensityOperator_partialTrace h.1 h.2

/-- The Public weighted Gram state has Euclidean norm one for unit components and
nonnegative weights with squared sum one. -/
theorem weighted_gram_state_norm {ψ : Fin r → QState (Fin d)} {w : Fin r → ℝ}
    (hψ : ∀ i, Normalized (ψ i)) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ^ 2 = 1) :
    ‖toEuclidean_fromVec (gramState ψ w)‖ = 1 :=
  (normalized_iff_norm_toEuclidean_fromVec _).mp (gramFirstRegisterDensity r d ψ hψ w hw hs).1

/-- Weighted unit columns recover the Public preparation amplitudes when the input
matrix is the conjugate-column matrix of those components. -/
theorem normalized_columns_eq_weighted_state {ψ : Fin r → QState (Fin d)} {w : Fin r → ℝ}
    (hψ : ∀ i, Normalized (ψ i)) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ^ 2 = 1) :
    normalizedColumnState (gramColumn ψ w) = gramState ψ w := by
  have hcol : conjugateColumnAmplitudes (gramColumn ψ w) = gramState ψ w := by
    funext p
    simp [conjugateColumnAmplitudes, gramColumn, gramState, RCLike.star_def]
  have hn : columnNorm (gramColumn ψ w) = 1 := by
    rw [columnNorm, hcol]
    exact weighted_gram_state_norm hψ hw hs
  rw [normalizedColumnState, hcol, hn]
  simp

/-- The conventional adjoint product on conjugated weighted columns agrees with the
Public first-register Gram matrix, so that existing weighted preparations supply the same
density input to copy QPE. -/
theorem column_gram_eq_weighted_gram {ψ : Fin r → QState (Fin d)} {w : Fin r → ℝ}
    (hψ : ∀ i, Normalized (ψ i)) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ^ 2 = 1) :
    columnGramDensity (gramColumn ψ w) = gramMatrix ψ w := by
  rw [← partial_trace_column_state, normalized_columns_eq_weighted_state hψ hw hs]
  exact (gramFirstRegisterDensity r d ψ hψ w hw hs).2.1

end Qatlib.Concepts.CopyEvolution.GramReadout
