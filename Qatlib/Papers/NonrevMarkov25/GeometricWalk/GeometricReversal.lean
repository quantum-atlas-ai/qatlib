/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.NonrevMarkov25.GroupSpectrum
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Geometric reversibilization from a positive eigenpair

For a row-stochastic kernel and a positive eigenpair of its flat discriminant, the
diagonal rescaling produces a row-stochastic kernel reversible with respect to the
squared eigenvector. The rescaling transports the discriminant and all its powers.
This develops the construction in [ClaudonPiquemalMonmarche2025], Supplementary
Proposition 26. A positive eigenpair is provided explicitly.

[Versioned supplement](https://arxiv.org/src/2501.05868v2/anc/Markov__SI-rev2.pdf)
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.NonrevMarkov25.GeometricWalk

open Matrix
open scoped BigOperators
open Qatlib.Papers.NonrevMarkov25.GroupSpectrum
open Qatlib.Foundations.MarkovChains.ReverseKernel (flat reverse)

variable {I : Type} [Fintype I]

/-- Entrywise rescaling of the flat discriminant by a right eigenvector and eigenvalue. -/
def geometricMatrix (P : RowKernel I) (c : ℝ) (r : I → ℝ) : Matrix I I ℝ :=
  fun i j => flatMatrix P i j * r j / (c * r i)

/-- The rescaled entries agree with the geometric mean involving the reversal
weighted by the squared eigenvector, as in Supplementary Equation (91). -/
theorem geometric_matrix_apply (P : RowKernel I) (c : ℝ) (hc : 0 < c) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (i j : I) :
    geometricMatrix P c r i j =
      Real.sqrt (P.transition i j * reverse P.transition (fun k => r k ^ 2) i j) / c := by
  have harg : P.transition i j * (r j ^ 2 * P.transition j i / r i ^ 2) =
      (P.transition i j * P.transition j i) * (r j / r i) ^ 2 := by
    field_simp [(hr i).ne']
  change Real.sqrt (P.transition i j * P.transition j i) * r j / (c * r i) =
    Real.sqrt (P.transition i j * (r j ^ 2 * P.transition j i / r i ^ 2)) / c
  rw [harg, Real.sqrt_mul (mul_nonneg (P.nonnegative i j) (P.nonnegative j i)),
    Real.sqrt_sq (div_nonneg (hr j).le (hr i).le)]
  field_simp [hc.ne', (hr i).ne']

/-- The positive eigenvalue identity normalizes every row of the geometric matrix. -/
theorem sum_geometric_row (P : RowKernel I) (c : ℝ) (hc : 0 < c) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (heigen : (flatMatrix P).mulVec r = fun i => c * r i) (i : I) :
    ∑ j, geometricMatrix P c r i j = 1 := by
  have hi := congrFun heigen i
  change ∑ j, flatMatrix P i j * r j = c * r i at hi
  simp only [geometricMatrix, ← Finset.sum_div, hi, div_self (mul_ne_zero hc.ne' (hr i).ne')]

/-- The geometric matrix is a row kernel whenever the rescaling uses a positive eigenpair. -/
def geometricRowKernel (P : RowKernel I) (c : ℝ) (hc : 0 < c) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (heigen : (flatMatrix P).mulVec r = fun i => c * r i) : RowKernel I where
  transition := geometricMatrix P c r
  nonnegative i j := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hr j).le)
    (mul_nonneg hc.le (hr i).le)
  rows i := sum_geometric_row P c hc r hr heigen i

/-- Squaring the eigenvector gives detailed balance for the geometric matrix. -/
theorem geometric_detailed_balance (P : RowKernel I) (c : ℝ) (hc : 0 < c) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (i j : I) :
    r i ^ 2 * geometricMatrix P c r i j = r j ^ 2 * geometricMatrix P c r j i := by
  have hs : flatMatrix P j i = flatMatrix P i j := by
    simp only [flatMatrix, flat, mul_comm (P.transition j i)]
  simp only [geometricMatrix, hs]
  field_simp [hc.ne', (hr i).ne', (hr j).ne']

/-- For a normalized positive eigenvector, its squared entries are a stationary
probability law for the geometric kernel. -/
theorem geometric_stationary_probability (P : RowKernel I) (c : ℝ) (hc : 0 < c) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (heigen : (flatMatrix P).mulVec r = fun i => c * r i)
    (hnormalized : ∑ i, r i ^ 2 = 1) :
    StationaryProbability (geometricRowKernel P c hc r hr heigen) (fun i => r i ^ 2) := by
  refine ⟨fun i => sq_nonneg (r i), hnormalized, fun j => ?_⟩
  change ∑ i, r i ^ 2 * geometricMatrix P c r i j = r j ^ 2
  calc
    _ = ∑ i, r j ^ 2 * geometricMatrix P c r j i :=
      Finset.sum_congr rfl fun i _ => geometric_detailed_balance P c hc r hr i j
    _ = _ := by rw [← Finset.mul_sum, sum_geometric_row P c hc r hr heigen j, mul_one]

variable [DecidableEq I]

/-- Conjugation by the positive diagonal recovers the flat discriminant divided by
its chosen eigenvalue. The two diagonal factors are coordinatewise inverses. -/
theorem geometric_diagonal_conjugacy (P : RowKernel I) (c : ℝ) (hc : 0 < c) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) :
    diagonal r * geometricMatrix P c r * diagonal (fun i => (r i)⁻¹) =
      c⁻¹ • flatMatrix P := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  simp only [geometricMatrix, Matrix.smul_apply, smul_eq_mul]
  field_simp [hc.ne', (hr i).ne', (hr j).ne']

/-- The powers of the geometric matrix have the same rescaling, with the eigenvalue
raised to the corresponding power. -/
theorem geometric_pow_apply (P : RowKernel I) (c : ℝ) (hc : 0 < c) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (n : ℕ) (i j : I) :
    (geometricMatrix P c r ^ n) i j = (flatMatrix P ^ n) i j * r j / (c ^ n * r i) := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst j
      simp [(hr i).ne']
    · simp [hij]
  | succ n ih =>
    rw [pow_succ (geometricMatrix P c r), pow_succ (flatMatrix P), mul_apply, mul_apply]
    simp_rw [ih]
    rw [Finset.sum_mul, Finset.sum_div, pow_succ c]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold geometricMatrix
    field_simp [hc.ne', (hr i).ne', (hr k).ne']

/-- A strictly positive power of the flat discriminant is equivalent to a strictly
positive power of the geometric matrix. -/
theorem geometric_positive_power_iff (P : RowKernel I) (c : ℝ) (hc : 0 < c) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (n : ℕ) :
    (∀ i j, 0 < (geometricMatrix P c r ^ n) i j) ↔
      ∀ i j, 0 < (flatMatrix P ^ n) i j := by
  constructor
  · intro h i j
    have hij := h i j
    rw [geometric_pow_apply P c hc r hr] at hij
    exact (mul_pos_iff_of_pos_right (hr j)).mp
      ((div_pos_iff_of_pos_right (mul_pos (pow_pos hc n) (hr i))).mp hij)
  · intro h i j
    rw [geometric_pow_apply P c hc r hr]
    exact div_pos (mul_pos (h i j) (hr j)) (mul_pos (pow_pos hc n) (hr i))

end Qatlib.Papers.NonrevMarkov25.GeometricWalk
