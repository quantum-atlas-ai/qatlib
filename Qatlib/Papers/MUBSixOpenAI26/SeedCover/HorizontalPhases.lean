/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Horizontal phase representatives of six-by-six matrices

Double centering of a real phase matrix gives its component with zero row and
column sums. The remainder is Frobenius-orthogonal to that subspace and can be
absorbed into unit-modulus row and column factors in the complex exponential.
These are the phase and norm assertions of [OpenAIMUBSix2026], Lemma 2.3.

[Versioned source](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf)
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.MUBSixOpenAI26.SeedCover

open scoped BigOperators

/-- The unwrapped real phase entries of a six-by-six matrix. -/
abbrev PhaseMatrix := Matrix (Fin 6) (Fin 6) ℝ

/-- The mean phase of a row. -/
def rowMean (z : PhaseMatrix) (i : Fin 6) : ℝ :=
  (∑ j, z i j) / 6

/-- The mean phase of a column. -/
def columnMean (z : PhaseMatrix) (j : Fin 6) : ℝ :=
  (∑ i, z i j) / 6

/-- The mean of the thirty-six phase entries. -/
def grandMean (z : PhaseMatrix) : ℝ :=
  (∑ i, ∑ j, z i j) / 36

/-- The double-centered phase matrix in Equation (2.1). -/
def doubleCenter (z : PhaseMatrix) : PhaseMatrix :=
  fun i j => z i j - rowMean z i - columnMean z j + grandMean z

/-- A horizontal phase matrix has zero sum in every row and column. -/
def IsHorizontal (z : PhaseMatrix) : Prop :=
  (∀ i, ∑ j, z i j = 0) ∧ ∀ j, ∑ i, z i j = 0

/-- The sum of the row means is six times the grand mean. -/
private theorem sum_row_mean (z : PhaseMatrix) : (∑ i, rowMean z i) = 6 * grandMean z := by
  simp only [rowMean, grandMean, ← Finset.sum_div]
  ring

/-- The sum of the column means is six times the grand mean. -/
private theorem sum_column_mean (z : PhaseMatrix) : (∑ j, columnMean z j) = 6 * grandMean z := by
  simp only [columnMean, grandMean, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

/-- Double centering makes all row sums and all column sums zero. -/
theorem double_center_horizontal (z : PhaseMatrix) : IsHorizontal (doubleCenter z) := by
  constructor
  · intro i
    have h : ∑ j, z i j = 6 * rowMean z i := by unfold rowMean; ring
    simp only [doubleCenter, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [h, sum_column_mean]
    ring
  · intro j
    have h : ∑ i, z i j = 6 * columnMean z j := by unfold columnMean; ring
    simp only [doubleCenter, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [h, sum_row_mean]
    ring

/-- Horizontal matrices are fixed by the double-centering map. -/
theorem double_center_eq_of_horizontal {z : PhaseMatrix} (hz : IsHorizontal z) :
    doubleCenter z = z := by
  have htotal : ∑ i, ∑ j, z i j = 0 := Finset.sum_eq_zero fun i _ => hz.1 i
  ext i j
  simp [doubleCenter, rowMean, columnMean, grandMean, hz.1 i, hz.2 j, htotal]

/-- Applying double centering twice gives the same matrix as applying it once. -/
theorem double_center_idempotent (z : PhaseMatrix) : doubleCenter (doubleCenter z) = doubleCenter z :=
  double_center_eq_of_horizontal (double_center_horizontal z)

/-- The discarded component is orthogonal in the Frobenius inner product to every
horizontal matrix. -/
theorem double_center_remainder_orthogonal (z x : PhaseMatrix) (hx : IsHorizontal x) :
    (∑ i, ∑ j, x i j * (z i j - doubleCenter z i j)) = 0 := by
  have hentry (i j : Fin 6) :
      z i j - doubleCenter z i j = (rowMean z i - grandMean z) + columnMean z j := by
    unfold doubleCenter
    ring
  simp_rw [hentry, mul_add, Finset.sum_add_distrib]
  have hrow : (∑ i, ∑ j, x i j * (rowMean z i - grandMean z)) = 0 := by
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, hx.1 i, zero_mul]
  have hcol : (∑ i, ∑ j, x i j * columnMean z j) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hx.2 j, zero_mul]
  rw [hrow, hcol, add_zero]

/-- The square of the real Frobenius norm of a phase matrix. -/
def frobeniusSq (z : PhaseMatrix) : ℝ := ∑ i, ∑ j, (z i j) ^ 2

/-- The squared Frobenius norm splits across the two orthogonal components. -/
theorem frobenius_sq_split (z : PhaseMatrix) :
    frobeniusSq z =
      frobeniusSq (doubleCenter z) + frobeniusSq (fun i j => z i j - doubleCenter z i j) := by
  calc
    frobeniusSq z = ∑ i, ∑ j, ((doubleCenter z i j) ^ 2 +
        2 * (doubleCenter z i j * (z i j - doubleCenter z i j)) +
        (z i j - doubleCenter z i j) ^ 2) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = frobeniusSq (doubleCenter z) +
        2 * (∑ i, ∑ j, doubleCenter z i j * (z i j - doubleCenter z i j)) +
        frobeniusSq (fun i j => z i j - doubleCenter z i j) := by
      simp only [frobeniusSq, Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
      rw [double_center_remainder_orthogonal z _ (double_center_horizontal z), mul_zero, add_zero]

/-- Double centering cannot increase the Frobenius norm. -/
theorem double_center_frobenius_le (z : PhaseMatrix) :
    Real.sqrt (frobeniusSq (doubleCenter z)) ≤ Real.sqrt (frobeniusSq z) := by
  apply Real.sqrt_le_sqrt
  have h : 0 ≤ frobeniusSq (fun i j => z i j - doubleCenter z i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  exact (le_add_of_nonneg_right h).trans_eq (frobenius_sq_split z).symm

/-- A phase in turns, interpreted as a complex number of unit modulus. -/
def turnPhase (t : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (2 * Real.pi * t) * Complex.I)

/-- The complex number defined by a phase in turns has modulus one. -/
theorem norm_turn_phase (t : ℝ) : ‖turnPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

/-- Addition of phases agrees with multiplication of the corresponding scalars. -/
theorem turn_phase_add (s t : ℝ) : turnPhase (s + t) = turnPhase s * turnPhase t := by
  unfold turnPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Changing a phase by an integer leaves its complex entry unchanged. -/
theorem turn_phase_add_int (t : ℝ) (k : ℤ) : turnPhase (t + (k : ℝ)) = turnPhase t := by
  have h : Complex.ofReal (2 * Real.pi * (k : ℝ)) * Complex.I =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  have hone : turnPhase (k : ℝ) = 1 := by
    rw [turnPhase, h, Complex.exp_int_mul_two_pi_mul_I]
  rw [turn_phase_add, hone, mul_one]

/-- Replacing an unwrapped difference by its horizontal part changes only the row
and column phase factors of the complex matrix. -/
theorem centered_difference_rephase (p z : PhaseMatrix) (i j : Fin 6) :
    turnPhase (p i j + doubleCenter z i j) =
      turnPhase (-rowMean z i + grandMean z) * turnPhase (p i j + z i j) *
        turnPhase (-columnMean z j) := by
  rw [← turn_phase_add, ← turn_phase_add]
  congr 1
  unfold doubleCenter
  ring

end Qatlib.Papers.MUBSixOpenAI26.SeedCover
