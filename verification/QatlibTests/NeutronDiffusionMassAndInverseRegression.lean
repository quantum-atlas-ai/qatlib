/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NeutronDiff26.MainResults.MassAssembly
import Qatlib.Papers.NeutronDiff26.MainResults.PreconditionerInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mass and inverse regression for the trilinear discretization

The consumer applies the exported estimates at positive mesh size, on a
nonzero coefficient vector and with unequal positive cell weights. The
inverse test compresses an inner inverse of a singular two-column lift.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Papers.NeutronDiff26.MainResults.Framework
open Qatlib.Papers.NeutronDiff26.MainResults

example :
    (1 / 1728 : ℝ) * sumSq (fun _ : Cube8 => 1) ≤
      rayleigh (cubeMassMatrix (1 / 2)) (fun _ => 1) := by
  convert (cube_mass_rayleigh_between (1 / 2) (by norm_num) (fun _ => 1)).1 using 1
  norm_num

example :
    ∃ u v : Cube8 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧
      cubeMassMatrix 1 *ᵥ u = (1 / 216 : ℝ) • u ∧
      cubeMassMatrix 1 *ᵥ v = (1 / 8 : ℝ) • v := by
  simpa using cube_mass_endpoints 1

/-- Two cell contributions sharing the same eight unconstrained coefficients. -/
private def cellRestriction (_ : Fin 2) : Matrix Cube8 Cube8 ℝ := 1

/-- Distinct nonzero material weights on the two cells. -/
private def cellWeights : Fin 2 → ℝ := ![1, 2]

/-- Both cells contribute positively to the assembled matrix. -/
private theorem cellWeights_nonnegative (t : Fin 2) : 0 ≤ cellWeights t := by
  fin_cases t <;> norm_num [cellWeights]

example :
    Sandwiched (assembledMass 1 cellRestriction cellWeights)
      (weightedIncidence cellRestriction cellWeights) (1 / 216) (1 / 8) := by
  simpa using assembled_mass_sandwich 1 (by norm_num) cellRestriction cellWeights
    cellWeights_nonnegative

example :
    RayleighBetween (assembledMass 1 cellRestriction cellWeights) (1 / 72) (3 / 8) := by
  have hI : RayleighBetween (weightedIncidence cellRestriction cellWeights) 3 3 := by
    intro x
    have hD : weightedIncidence cellRestriction cellWeights = (3 : ℝ) •
        (1 : Matrix Cube8 Cube8 ℝ) := by
      ext i j
      simp [weightedIncidence, cellRestriction, cellWeights, Fin.sum_univ_two]
      ring
    rw [hD]
    have hQ : rayleigh ((3 : ℝ) • (1 : Matrix Cube8 Cube8 ℝ)) x = 3 * sumSq x := by
      simp [rayleigh, sumSq, Matrix.one_apply, mul_ite, pow_two]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact ⟨hQ.ge, hQ.le⟩
  convert assembled_mass_rayleigh_between cellRestriction cellWeights
    cellWeights_nonnegative 3 3 hI 1 (by norm_num) using 1 <;> norm_num

/-- A positive stiffness matrix with one fine degree of freedom. -/
private def stiffness : Matrix (Fin 1) (Fin 1) ℝ := !![3]

/-- A single coarse column, to be appended to the fine identity. -/
private def coarseColumn : Matrix (Fin 1) (Fin 1) ℝ := !![2]

/-- The Moore–Penrose inverse of the lift with row `[2, 1]` and stiffness three. -/
private def liftedInverse : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks !![(4 / 75 : ℝ)] !![(2 / 75 : ℝ)] !![(2 / 75 : ℝ)] !![(1 / 75 : ℝ)]

example :
    let F := fromCols coarseColumn (1 : Matrix (Fin 1) (Fin 1) ℝ)
    F * liftedInverse * Fᵀ = stiffness⁻¹ := by
  apply bpx_inverse_of_finest_identity
  · norm_num [stiffness, Matrix.det_fin_one]
  · dsimp only
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [stiffness, coarseColumn, liftedInverse, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one, fromCols, Matrix.one_apply]

#print axioms cube_mass_rayleigh_between
#print axioms cube_mass_endpoints
#print axioms assembled_mass_sandwich
#print axioms assembled_mass_rayleigh_between
#print axioms compress_inner_inverse_eq_inverse
#print axioms bpx_inverse_of_finest_identity
