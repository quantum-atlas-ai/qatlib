/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Transport of finite real first moments and covariance

The mean is the weighted sum of a finite family of real observations.
Covariance is the weighted sum of their centered outer products. It is
positive semidefinite for nonnegative weights and transforms by congruence
under any real linear matrix, including a symplectic propagator. Quantum
state moment identities and uncertainty remain separate.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Qatlib.Foundations.SymplecticMath

variable {Ω ι κ : Type*} [Fintype Ω]

/-- The first moment of finitely many weighted observations. -/
def weightedPhaseMean (weight : Ω → ℝ) (observation : Ω → ι → ℝ) : ι → ℝ :=
  ∑ z, weight z • observation z

/-- The covariance built from centered outer products of the observations. -/
def centeredPhaseCovariance (weight : Ω → ℝ) (observation : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ z, weight z • Matrix.vecMulVec
    (observation z - weightedPhaseMean weight observation)
    (observation z - weightedPhaseMean weight observation)

/-- Normalized weights make the first moment shift by an added constant vector. -/
theorem weightedPhaseMean_translate (weight : Ω → ℝ) (observation : Ω → ι → ℝ)
    (htotal : ∑ z, weight z = 1) (offset : ι → ℝ) :
    weightedPhaseMean weight (fun z => observation z + offset) =
      weightedPhaseMean weight observation + offset := by
  simp only [weightedPhaseMean, smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, htotal, one_smul]

/-- The first moment is transported by the same matrix as each observation. -/
theorem weightedPhaseMean_mulVec [Fintype ι] (S : Matrix κ ι ℝ)
    (weight : Ω → ℝ) (observation : Ω → ι → ℝ) :
    weightedPhaseMean weight (fun z => S *ᵥ observation z) =
      S *ᵥ weightedPhaseMean weight observation := by
  simp only [weightedPhaseMean, Matrix.mulVec_sum, Matrix.mulVec_smul]

/-- The second moment after centering is positive semidefinite for nonnegative weights. -/
theorem centeredPhaseCovariance_posSemidef [Finite ι] (weight : Ω → ℝ)
    (observation : Ω → ι → ℝ) (hnonneg : ∀ z, 0 ≤ weight z) :
    (centeredPhaseCovariance weight observation).PosSemidef := by
  unfold centeredPhaseCovariance
  apply Matrix.posSemidef_sum
  intro z _
  let centered := observation z - weightedPhaseMean weight observation
  have hcentered : (Matrix.vecMulVec centered centered).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star centered
  exact hcentered.smul (hnonneg z)

/-- Linear propagation sends the covariance to the congruence by the same matrix. -/
theorem centeredPhaseCovariance_mulVec [Fintype ι] (S : Matrix κ ι ℝ)
    (weight : Ω → ℝ) (observation : Ω → ι → ℝ) :
    centeredPhaseCovariance weight (fun z => S *ᵥ observation z) =
      S * centeredPhaseCovariance weight observation * Sᵀ := by
  simp only [centeredPhaseCovariance, weightedPhaseMean_mulVec, ← Matrix.mulVec_sub]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

/-- When the first moment vanishes, the centered covariance is the raw second moment. -/
theorem centeredPhaseCovariance_of_mean_zero (weight : Ω → ℝ) (observation : Ω → ι → ℝ)
    (hmean : weightedPhaseMean weight observation = 0) :
    centeredPhaseCovariance weight observation =
      ∑ z, weight z • Matrix.vecMulVec (observation z) (observation z) := by
  simp only [centeredPhaseCovariance, hmean, sub_zero]

end Qatlib.Foundations.SymplecticMath
