/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Probability.Chains.MarkovChains.FlatSpectrum.EuclideanBounds

@[expose] public section

/-!
# Positive weights and the flat discriminant

A positive eigenvector of a symmetric nonnegative matrix with eigenvalue one
gives a stochastic kernel whose flat discriminant recovers the matrix.
Taking entrywise square roots gives the row-normalized factors used in
[ChildsEtAl2007], Claim 8. The construction takes the positive eigenvector as input.

For positive weights, the image of their square roots under the flat discriminant
is given by the row affinities with the weighted reverse, as in
[ClaudonPiquemalMonmarche2025], SI Proposition 11. Stationarity makes the reverse
stochastic and the affinities overlaps of probability amplitudes.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators
open Qatlib.Foundations.MarkovChains.ReverseKernel (flat reverse Stationary)

namespace Qatlib.Foundations.MarkovChains.FlatSpectrum

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Change coordinates using positive eigenvector weights, so a fixed vector becomes constant. -/
noncomputable def kernelOfPositiveEigenvector (H : Matrix I I ℝ) (r : I → ℝ) :
    Matrix I I ℝ := fun x y => H x y * r y / r x

/-- A nonnegative matrix with a positive fixed vector yields a row-stochastic kernel. -/
theorem kernelOfPositiveEigenvector_mem_rowStochastic (H : Matrix I I ℝ) (r : I → ℝ)
    (hn : ∀ x y, 0 ≤ H x y) (hr : ∀ x, 0 < r x) (he : H *ᵥ r = r) :
    kernelOfPositiveEigenvector H r ∈ rowStochastic ℝ I := by
  apply mem_rowStochastic_iff_sum.mpr
  refine ⟨fun x y => div_nonneg (mul_nonneg (hn x y) (hr y).le) (hr x).le, ?_⟩
  intro x
  change (∑ y, H x y * r y / r x) = 1
  rw [← Finset.sum_div, show (∑ y, H x y * r y) = r x from congrFun he x, div_self (hr x).ne']

omit [Fintype I] [DecidableEq I] in
/-- For a symmetric nonnegative matrix, its flat discriminant after the positive change
of coordinates recovers the original matrix. -/
theorem flat_kernelOfPositiveEigenvector (H : Matrix I I ℝ) (r : I → ℝ)
    (hs : Hᵀ = H) (hn : ∀ x y, 0 ≤ H x y) (hr : ∀ x, 0 < r x) :
    flat (kernelOfPositiveEigenvector H r) = H := by
  ext x y
  change Real.sqrt ((H x y * r y / r x) * (H y x * r x / r y)) = H x y
  have hyx : H y x = H x y := congrFun (congrFun hs x) y
  rw [hyx, show (H x y * r y / r x) * (H x y * r x / r y) = (H x y) ^ 2 by
    field_simp [(hr x).ne', (hr y).ne']]
  exact Real.sqrt_sq (hn x y)

/-- The stochastic realization yields a square-root factor with unit Euclidean row norms
whose entrywise product with its transpose recovers the symmetric matrix. -/
theorem exists_unit_row_factor_of_positive_fixed_vector (H : Matrix I I ℝ) (r : I → ℝ)
    (hs : Hᵀ = H) (hn : ∀ x y, 0 ≤ H x y) (hr : ∀ x, 0 < r x) (he : H *ᵥ r = r) :
    ∃ A : Matrix I I ℝ, (∀ x, ‖WithLp.toLp 2 (A x)‖ = 1) ∧
      ∀ x y, A x y * A y x = H x y := by
  let P := kernelOfPositiveEigenvector H r
  have hP := kernelOfPositiveEigenvector_mem_rowStochastic H r hn hr he
  have hflat : flat P = H := flat_kernelOfPositiveEigenvector H r hs hn hr
  refine ⟨fun x y => Real.sqrt (P x y), ?_, ?_⟩
  · intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    change (∑ y, (Real.sqrt (P x y)) ^ 2) = 1 ^ 2
    calc
      _ = ∑ y, P x y := Finset.sum_congr rfl fun y _ => Real.sq_sqrt (hP.1 x y)
      _ = _ := by rw [sum_row_of_mem_rowStochastic hP, one_pow]
  · intro x y
    exact (Real.sqrt_mul (hP.1 x y) (P y x)).symm.trans (congrFun (congrFun hflat x) y)

/-- Weighted reverse row affinities give the flat discriminant's action on square-root weights. -/
theorem flat_mulVec_sqrt_weight (P : Matrix I I ℝ) (hP : P ∈ rowStochastic ℝ I)
    (π : I → ℝ) (hπ : ∀ x, 0 < π x) (x : I) :
    (flat P *ᵥ (fun y => Real.sqrt (π y))) x =
      Real.sqrt (π x) * ∑ y, Real.sqrt (P x y * reverse P π x y) := by
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change Real.sqrt (P x y * P y x) * Real.sqrt (π y) =
    Real.sqrt (π x) * Real.sqrt (P x y * (π y * P y x / π x))
  rw [← Real.sqrt_mul (mul_nonneg (hP.1 x y) (hP.1 y x)), ← Real.sqrt_mul (hπ x).le]
  congr 1
  field_simp [(hπ x).ne']

/-- The square-root weights satisfy the eigenvector equation exactly when all reverse
row affinities equal the proposed eigenvalue. -/
theorem flat_mulVec_sqrt_weight_eq_smul_iff (P : Matrix I I ℝ)
    (hP : P ∈ rowStochastic ℝ I) (π : I → ℝ) (hπ : ∀ x, 0 < π x) (μ : ℝ) :
    flat P *ᵥ (fun y => Real.sqrt (π y)) = μ • (fun y => Real.sqrt (π y)) ↔
      ∀ x, (∑ y, Real.sqrt (P x y * reverse P π x y)) = μ := by
  rw [funext_iff]
  apply forall_congr'
  intro x
  rw [flat_mulVec_sqrt_weight P hP π hπ, Pi.smul_apply, smul_eq_mul,
    mul_comm μ, mul_right_inj' (Real.sqrt_pos.mpr (hπ x)).ne']

end Qatlib.Foundations.MarkovChains.FlatSpectrum
