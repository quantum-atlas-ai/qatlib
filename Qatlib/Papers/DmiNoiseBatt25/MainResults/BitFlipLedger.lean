/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Diagonal bit flips with a fixed, unit-gap battery Hamiltonian

Use the excited-first basis of arXiv:2508.11333v1, equations (1), (4) and (10).
The map is the convex combination of identity and conjugation by Pauli X.
For a diagonal state at unit gap, its passive energy is the smaller
diagonal eigenvalue, as in the source's decreasing-eigenvalue assignment.
-/

@[expose] public section

open scoped Matrix

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger

/-- The Pauli X gate acts in the excited-first energy basis. -/
def flipGate : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Embed the two physical populations into a complex density matrix. -/
def populations (excited ground : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(excited : ℂ), 0; 0, (ground : ℂ)]

/-- Evaluate the source's random-unitary bit-flip channel at a no-flip probability. -/
def bitFlip (noFlip : ℝ) (state : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (noFlip : ℂ) • state + ((1 - noFlip : ℝ) : ℂ) • (flipGate * state * flipGateᴴ)

/-- The Pauli X branch is unitary. -/
theorem flip_gate_unitary : flipGateᴴ * flipGate = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flipGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_two]

/-- Applying the physical channel to a diagonal input multiplies the populations by its stochastic matrix. -/
theorem bit_flip_populations (noFlip excited ground : ℝ) :
    bitFlip noFlip (populations excited ground) =
      populations (noFlip * excited + (1 - noFlip) * ground)
        (noFlip * ground + (1 - noFlip) * excited) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bitFlip, populations, flipGate, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul, smul_eq_mul]

/-- Evaluate the passive energy subtraction at unit gap for diagonal populations. -/
def diagonalErgotropy (excited ground : ℝ) : ℝ := excited - min excited ground

/-- For p=1/4, one application and two applications give exact physical diagonal states. -/
theorem exact_first_and_second :
    bitFlip (1 / 4) (populations 1 0) = populations (1 / 4) (3 / 4) ∧
    bitFlip (1 / 4) (bitFlip (1 / 4) (populations 1 0)) =
      populations (5 / 8) (3 / 8) := by
  constructor
  · rw [bit_flip_populations]
    norm_num
  · rw [bit_flip_populations, bit_flip_populations]
    norm_num

/-- The exact first and second states have ergotropies zero and one quarter respectively. -/
theorem exact_first_and_second_ergotropy :
    diagonalErgotropy (1 / 4) (3 / 4) = 0 ∧
      diagonalErgotropy (5 / 8) (3 / 8) = 1 / 4 := by
  unfold diagonalErgotropy
  rw [min_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
  rw [min_eq_right (by norm_num : (3 / 8 : ℝ) ≤ 5 / 8)]
  norm_num

/-- Across the open probability interval the multiplier's modulus is less than one. -/
theorem signed_multiplier_bound (noFlip : ℝ) (hpos : 0 < noFlip) (hlt : noFlip < 1) :
    |2 * noFlip - 1| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

/-- A no-flip probability of one quarter makes the source multiplier negative. -/
theorem multiplier_at_one_quarter : (2 * (1 / 4 : ℝ) - 1) = -(1 / 2) := by
  norm_num

/-- Read both diagonal populations and evaluate their passive energy subtraction. -/
def diagonalWork (state : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  diagonalErgotropy (state 0 0).re (state 1 1).re

/-- For a diagonal density matrix the diagonal work agrees with the population formula. -/
theorem diagonalWork_populations (e g : ℝ) :
    diagonalWork (populations e g) = diagonalErgotropy e g := by
  simp [diagonalWork, populations]

/-- At maximum charge, a second bit flip increases the extractable work from zero to one quarter. -/
theorem second_bit_flip_recovers_work :
    diagonalWork (bitFlip (1 / 4) (populations 1 0)) = 0 ∧
      diagonalWork (bitFlip (1 / 4) (bitFlip (1 / 4) (populations 1 0))) = 1 / 4 := by
  obtain ⟨first, second⟩ := exact_first_and_second
  constructor
  · rw [first, diagonalWork_populations]
    exact exact_first_and_second_ergotropy.1
  · rw [second, diagonalWork_populations]
    exact exact_first_and_second_ergotropy.2

end Qatlib.Papers.DmiNoiseBatt25.MainResults.BitFlipLedger
