/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.SchattenDiamond.SchattenNorm.TracePairing

/-!
# Rectangular Schatten norm regression

A two-by-two diagonal with unequal positive singular values is embedded as a rectangular
corner. The tests evaluate the endpoints, instantiate an interior trace-duality result,
and exercise empty dimensions and a nontrivial entrywise multiplier.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.SchattenDiamond.SchattenNorm

/-- The two distinct, positive singular values of the test matrix. -/
private def singularData (i : Bool) : ℝ := if i then 2 else 1

/-- A square matrix with singular values one and two. -/
private def fullRankDiagonal : Matrix Bool Bool ℂ := Matrix.diagonal fun i => (singularData i : ℂ)

/-- A rectangular matrix, with an additional zero row contributed by coordinate embedding. -/
private def rectangularFixture : Matrix (Bool ⊕ (Bool ⊕ PEmpty)) Bool ℂ :=
  embed (coordM (M := Bool) (N := Bool) (K := PEmpty)) 1 fullRankDiagonal

example (p : Exponent) : schattenNorm p rectangularFixture = schattenNorm p fullRankDiagonal :=
  schattenNorm_embed _ _ _ coordM_iso (by simp) _

/-- The rectangular corner retains the sum of both singular values. -/
private theorem fixture_trace_norm : schattenNorm .one rectangularFixture = 3 := by
  rw [rectangularFixture, schattenNorm_embed _ _ _ coordM_iso (by simp)]
  change schattenNorm (.finite 1 le_rfl) fullRankDiagonal = _
  rw [fullRankDiagonal, schattenNorm_diagonal _ _ _]
  · norm_num [Fintype.sum_bool, singularData]
  · intro i
    cases i <;> norm_num [singularData]

/-- The Frobenius norm retains the Euclidean length of the two singular values. -/
private theorem fixture_frobenius_norm : schattenNorm .two rectangularFixture = Real.sqrt 5 := by
  rw [rectangularFixture, schattenNorm_embed _ _ _ coordM_iso (by simp)]
  change schattenNorm (.finite 2 (by norm_num)) fullRankDiagonal = _
  rw [fullRankDiagonal, schattenNorm_diagonal _ _ _]
  · norm_num [Fintype.sum_bool, singularData, Real.rpow_two, Real.sqrt_eq_rpow]
  · intro i
    cases i <;> norm_num [singularData]

example : schattenNorm .infinity rectangularFixture = 2 := by
  rw [rectangularFixture, schattenNorm_embed _ _ _ coordM_iso (by simp),
    schattenNorm_infinity, fullRankDiagonal, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_
    intro i
    cases i <;> norm_num [singularData, Complex.norm_real]
  · have h := norm_le_pi_norm (fun i => (singularData i : ℂ)) true
    simpa [singularData, Complex.norm_real] using h

example : rectangularFixture ≠ 0 := by
  intro h
  simpa [h] using fixture_trace_norm

example : schattenNorm .one (rectangularFixtureᴴ * rectangularFixture) ≤ 5 := by
  have h := schattenNorm_mul_le .one .two .two rectangularFixtureᴴ rectangularFixture
    (by norm_num [Exponent.one, Exponent.two, Exponent.reciprocal])
  rw [schattenNorm_conjTranspose, fixture_frobenius_norm, ← pow_two,
    Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))] at h
  exact h

example : ∃ B : Matrix (Bool ⊕ (Bool ⊕ PEmpty)) Bool ℂ,
    schattenNorm (.finite (3 / 2) (by norm_num)) B ≤ 1 ∧
    ‖Matrix.trace (Bᴴ * rectangularFixture)‖ = (9 : ℝ) ^ (3 : ℝ)⁻¹ := by
  obtain ⟨B, hB, he⟩ :=
    (schattenNorm_trace_dual (.finite 3 (by norm_num)) (.finite (3 / 2) (by norm_num))
      (by norm_num [Exponent.reciprocal]) rectangularFixture).1
  refine ⟨B, hB, ?_⟩
  rw [he, rectangularFixture, schattenNorm_embed _ _ _ coordM_iso (by simp)]
  rw [fullRankDiagonal, schattenNorm_diagonal _ _ _]
  · norm_num [Fintype.sum_bool, singularData, Real.rpow_natCast]
  · intro i
    cases i <;> norm_num [singularData]

example : schattenNorm .two (rectangularFixture + rectangularFixture) ≤
    schattenNorm .two rectangularFixture + schattenNorm .two rectangularFixture :=
  schattenNorm_add_le _ _ _

example (A : Matrix (Fin 0) Bool ℂ) : schattenNorm .two A = 0 :=
  schattenNorm_empty _ _ (.inl inferInstance)

example (A : Matrix Bool (Fin 0) ℂ) : schattenNorm .infinity A = 0 :=
  schattenNorm_empty _ _ (.inr inferInstance)

example :
    schattenNorm .two (rowColumnSchur (fun _ => (2 : ℂ)) (fun j => if j then 0 else 1)
      rectangularFixture) ≤
    ‖(fun _ : Bool ⊕ (Bool ⊕ PEmpty) => (2 : ℂ))‖ *
      ‖(fun j : Bool => if j then (0 : ℂ) else 1)‖ * schattenNorm .two rectangularFixture :=
  schattenNorm_rowColumnSchur_le _ _ _ _

#print axioms schattenNorm_even_moment
#print axioms schattenNorm_two
#print axioms Qatlib.Foundations.SchattenDiamond.SchattenNorm.schattenNorm_mul_le
#print axioms schattenNorm_trace_dual
#print axioms schattenNorm_add_le
#print axioms schattenNorm_smul
#print axioms schattenNorm_eq_zero
#print axioms schattenNorm_rowColumnSchur_le
#print axioms schattenNorm_schur_factorization_le
