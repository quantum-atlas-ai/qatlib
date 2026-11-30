/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QDecoding25.StrongConverse.TypicalSubspace

/-! Two distinct phase-modulated states with positive retained and discarded Born mass
exercise the finite-block converse against a two-outcome projective measurement. -/

set_option warningAsError true

namespace QatlibTests.QDecodingTypicalSubspaceRegression

open scoped ComplexOrder Matrix
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QDecoding25.MainResults (POVM povmSuccess)
open Qatlib.Papers.QDecoding25.StrongConverse

private noncomputable def states (c j : Fin 2) : ℂ :=
  if j = 0 then ((12 / 13 : ℝ) : ℂ)
  else if c = 0 then ((5 / 13 : ℝ) : ℂ) * Complex.I
  else -(((5 / 13 : ℝ) : ℂ) * Complex.I)

private def retained : Finset (Fin 2) := {0}

private def basisProjection (c : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j => if j = c then 1 else 0

private def measurement : POVM (Fin 2) 2 where
  op := basisProjection
  pos c := Matrix.PosSemidef.diagonal fun j => by
    by_cases h : j = c <;> simp [h]
  total := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, basisProjection]

/-- Both input states are unit vectors, with the same strictly positive omitted mass. -/
private theorem states_normalized (c : Fin 2) : Normalized (states c) := by
  fin_cases c <;> norm_num [Normalized, Fin.sum_univ_two, states, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]

/-- The retained basis vector carries probability 144/169 for both distinct codeword states. -/
private theorem states_retained_mass (c : Fin 2) :
    ∑ j ∈ retained, ‖states c j‖ ^ 2 = (144 / 169 : ℝ) := by
  norm_num [retained, states, Complex.norm_real, Real.norm_eq_abs]

/-- The truncation overlap for the phase-modulated example is exactly 12/13. -/
private theorem truncation_overlap (c : Fin 2) :
    Normalized (normalizedTruncation retained (states c)) ∧
      Inner (states c) (normalizedTruncation retained (states c)) = ((12 / 13 : ℝ) : ℂ) := by
  have h := normalized_truncation_inner retained (states c) (by norm_num)
    (states_retained_mass c)
  rwa [show Real.sqrt (144 / 169) = 12 / 13 by
    rw [show (144 / 169 : ℝ) = (12 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

/-- The fixed measurement's success changes by at most 5/13 upon truncating the states. -/
example : |povmSuccess measurement states -
    povmSuccess measurement (fun c => normalizedTruncation retained (states c))| ≤ 5 / 13 := by
  apply povm_success_perturbation measurement _ _ states_normalized
    (fun c => (truncation_overlap c).1) (by norm_num)
  intro c
  rw [(truncation_overlap c).2, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 13),
    show (1 - (12 / 13 : ℝ) ^ 2) = (5 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The two-outcome decoder succeeds on the rank-one truncations with probability at most 1/2. -/
example : povmSuccess measurement (fun c => normalizedTruncation retained (states c)) ≤ 1 / 2 := by
  have hP : (basisProjection 0).IsHermitian := by
    simp only [Matrix.IsHermitian, basisProjection, Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [Pi.star_apply, hi]
  have hPP : basisProjection 0 * basisProjection 0 = basisProjection 0 := by
    simp only [basisProjection, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  have hfix (c : Fin 2) :
      basisProjection 0 *ᵥ normalizedTruncation retained (states c) =
        normalizedTruncation retained (states c) := by
    funext i
    fin_cases i <;> simp [basisProjection, Matrix.mulVec_diagonal, normalizedTruncation, retained]
  have htrace : (basisProjection 0).trace.re = 1 := by
    norm_num [basisProjection, Fin.sum_univ_two]
  simpa [htrace] using
    povm_success_le_projection_rank measurement _ (fun c => (truncation_overlap c).1)
      (basisProjection 0) hP hPP hfix

/-- The finite-block converse gives the nontrivial success bound 1/2 + 5/13. -/
example : povmSuccess measurement states ≤ 23 / 26 := by
  have h := povm_success_le_typical_card_add_sqrt_defect measurement states states_normalized
    retained (by norm_num) states_retained_mass
  rw [show (1 - (144 / 169 : ℝ)) = (5 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  norm_num [retained] at h ⊢
  exact h

/-- The same concrete codeword ensemble satisfies the per-coordinate overlap-weight bound. -/
example : povmSuccess measurement states ≤ 1 / ((144 / 169) * 2) + 5 / 13 := by
  have h := povm_success_le_inv_typical_weight_add_sqrt_defect measurement states
    states_normalized retained (m := 144 / 169) (A := 144 / 169)
    (by norm_num) (by norm_num) states_retained_mass (by
      intro c j hj
      have hj0 : j = 0 := by simpa [retained] using hj
      subst j
      norm_num [states, Complex.norm_real, Real.norm_eq_abs])
  rw [show (1 - (144 / 169 : ℝ)) = (5 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  simpa using h

#print axioms normalized_truncation_inner
#print axioms povm_success_perturbation
#print axioms povm_success_le_projection_rank
#print axioms povm_success_le_typical_card_add_sqrt_defect
#print axioms povm_success_le_inv_typical_weight_add_sqrt_defect

end QatlibTests.QDecodingTypicalSubspaceRegression
