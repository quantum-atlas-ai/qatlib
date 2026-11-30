/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OneDimSim15.MainResults.ResidualEvolution

/-!
# Finite witnesses for residual-controlled oscillator evolution

The tests use a nondiagonal two-level Hamiltonian and run two successive
Jaynes–Cummings pulses on a two-point oscillator with a separate qubit.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix WithLp
open Qatlib.Papers.OneDimSim15.MainResults
open Qatlib.Papers.OneDimSim15.MainResults
open scoped Matrix.Norms.L2Operator

/-- The Pauli-X Hamiltonian exchanges the two basis vectors. -/
private theorem pauli_x_hermitian : sigmaX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX]

/-- The initial basis vector has a nonzero residual at reference energy zero. -/
private theorem pauli_x_initial_residual :
    matrixAction sigmaX (toLp 2 (basisVec (0 : Fin 2))) ≠ 0 := by
  intro h
  have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
  norm_num [basisVec, sigmaX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hcoord

example :
    ‖matrixAction (propagate sigmaX 1) (toLp 2 (basisVec (0 : Fin 2))) -
      toLp 2 (basisVec (0 : Fin 2))‖ ≤ ‖matrixAction sigmaX (toLp 2 (basisVec (0 : Fin 2)))‖ := by
  simpa using norm_propagate_sub_phase_le sigmaX pauli_x_hermitian 0 1 (toLp 2 (basisVec (0 : Fin 2)))

/-- Consecutive targets are distinct oscillator basis vectors with unit amplitudes. -/
private def target (n : ℕ) : Fin 2 → ℂ :=
  basisVec (if n % 2 = 0 then 0 else 1)

/-- The two signed residuals are measured on the actual two-point grid matrix. -/
private def residualBudget (n : ℕ) : ℝ :=
  let p : EuclideanSpace ℂ (Fin 2 × Fin 2) := toLp 2 (gammaVec (target n) (target (n + 1)) 1)
  let m : EuclideanSpace ℂ (Fin 2 × Fin 2) := toLp 2 (gammaVec (target n) (target (n + 1)) (-1))
  let e : ℂ := (Real.sqrt ((n : ℝ) + 1) : ℂ)
  max ‖matrixAction (jcHam 2) p - e • p‖ ‖matrixAction (jcHam 2) m + e • m‖

example : target 0 ≠ target 1 := by
  intro h
  have hcoord := congrFun h 0
  norm_num [target, basisVec] at hcoord

example :
    ‖matrixAction (jcEvolve 2 (Real.pi / (2 * Real.sqrt (((0 : ℕ) : ℝ) + 1))))
      (toLp 2 (tensorVec (target 0) qubit0)) + Complex.I •
        toLp 2 (tensorVec (target 1) qubit1)‖ ≤ Real.pi * residualBudget 0 :=
  norm_jc_transfer_le 2 0 (target 0) (target 1) (residualBudget 0) (le_max_left _ _) (le_max_right _ _)

example : ‖jcLadder 2 (toLp 2 (tensorVec (target 0) qubit0)) 2 -
      toLp 2 (tensorVec (target 2) qubit0)‖ ≤ Real.pi * (residualBudget 0 + residualBudget 1) := by
  simpa [Finset.sum_range_succ] using norm_jc_ladder_sub_target_le 2 2 target residualBudget
    (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _)

/-- A dimension-indexed fixture with distinct populated targets on the two-point grid. -/
private def gridTarget (N n : ℕ) : Fin N → ℂ :=
  if h : N = 2 then fun i => target n (Fin.cast h i) else 0

example :
    ‖matrixAction (jcEvolve 2 (Real.pi / (2 * Real.sqrt (((0 : ℕ) : ℝ) + 1))))
      (toLp 2 (tensorVec (target 0) qubit0)) + Complex.I •
        toLp 2 (tensorVec (target 1) qubit1)‖ ≤ Real.pi * (Real.exp 2 * residualBudget 0) := by
  have hδ : 0 ≤ residualBudget 0 := (norm_nonneg _).trans (le_max_left _ _)
  have hcancel : Real.exp 2 * residualBudget 0 * Real.exp (-(1 : ℝ) * ((2 : ℕ) : ℝ)) =
      residualBudget 0 := by
    rw [mul_right_comm, ← Real.exp_add]
    norm_num
  have hgrid (n : ℕ) : gridTarget 2 n = target n := by
    funext i
    simp [gridTarget]
  have hzero (N n : ℕ) (h : N ≠ 2) (σ : ℂ) :
      gammaVec (gridTarget N n) (gridTarget N (n + 1)) σ = 0 := by
    have hTensor (b : Fin 2 → ℂ) : tensorVec (0 : Fin N → ℂ) b = 0 := by
      funext i
      simp [tensorVec]
    simp [gridTarget, h, gammaVec, hTensor]
  have hlevel (n : ℕ) (hn : (n : ℝ) ≤ 1 / 4 * ((2 : ℕ) : ℝ)) : n = 0 := by
    by_contra hn0
    have : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
    norm_num at hn
    linarith
  obtain ⟨N, hN, _, _, _, herror⟩ :=
    exists_jc_transfer_grid 2 (1 / 4) 1 (Real.exp 2 * residualBudget 0) (by norm_num) (by norm_num)
      (mul_nonneg (Real.exp_pos _).le hδ) gridTarget (by
        intro N n _ hn
        by_cases h : N = 2
        · subst N
          have hn0 := hlevel n hn
          subst n
          rw [hgrid, hgrid, hcancel]
          exact le_max_left _ _
        · simp only [hzero N n h, toLp_zero, map_zero, smul_zero, sub_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hδ) (Real.exp_pos _).le) (by
        intro N n _ hn
        by_cases h : N = 2
        · subst N
          have hn0 := hlevel n hn
          subst n
          rw [hgrid, hgrid, hcancel]
          exact le_max_right _ _
        · simp only [hzero N n h, toLp_zero, map_zero, smul_zero, add_zero, norm_zero]
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hδ) (Real.exp_pos _).le)
      0 1 zero_lt_one le_rfl
  have hN₂ : N = 2 := by simpa using hN
  rw [hN₂] at herror
  simpa only [hgrid, mul_one] using herror 0 le_rfl

#print axioms norm_propagate_sub_phase_le
#print axioms norm_jc_transfer_le
#print axioms norm_jc_ladder_sub_target_le
#print axioms exists_jc_transfer_grid
