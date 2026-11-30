/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.MarkovChains.FlatSpectrum.EndpointBalance
import Qatlib.Foundations.MarkovChains.FlatSpectrum.PositiveWeights
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Flat discriminant consumer tests

The two-state swap attains both spectral endpoints. A three-state directed lazy
cycle is distinct from its reverse and has flat discriminant equal to half the
identity. A positive nonconstant fixed vector gives a stochastic realization of
a symmetric two-state matrix.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
open Qatlib.Foundations.MarkovChains.ReverseKernel (flat reverse Stationary)
open Qatlib.Foundations.MarkovChains.FlatSpectrum (flat_reverse)
open Qatlib.Foundations.MarkovChains.FlatSpectrum

/-- The deterministic two-state swap. -/
private def swapKernel : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The two-state swap is stochastic. -/
private theorem swap_stochastic : swapKernel ∈ rowStochastic ℝ (Fin 2) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [swapKernel]
  · intro x
    fin_cases x <;> norm_num [Fin.sum_univ_two, swapKernel]

/-- Each ordered pair of states in the swap is connected by a positive path. -/
private theorem swap_connected :
    ∀ x y : Fin 2, Relation.ReflTransGen (fun a b => 0 < swapKernel a b) x y := by
  intro x y
  fin_cases x <;> fin_cases y
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by norm_num [swapKernel])
  · exact Relation.ReflTransGen.single (by norm_num [swapKernel])
  · exact Relation.ReflTransGen.refl

/-- Uniform weights balance the swap. -/
private theorem swap_reversible : ReversibleProbability swapKernel (fun _ => 1 / 2) := by
  refine ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [swapKernel]

example : ‖flat swapKernel‖ = 1 := by
  have h := (one_mem_spectrum_flat_iff swapKernel swap_stochastic swap_connected).mpr
    ⟨fun _ => 1 / 2, swap_reversible⟩
  exact le_antisymm (flat_opNorm_le_one swapKernel swap_stochastic)
    (by simpa only [norm_one] using spectrum.norm_le_norm_of_mem h)

example : (-1 : ℝ) ∈ spectrum ℝ (flat swapKernel) := by
  refine (neg_one_mem_spectrum_flat_iff swapKernel swap_stochastic swap_connected).mpr
    ⟨⟨fun _ => 1 / 2, swap_reversible⟩, fun x => decide (x = 0), ?_⟩
  intro x y h
  fin_cases x <;> fin_cases y <;> norm_num [swapKernel] at h
  all_goals decide

/-- A lazy directed cycle with no backward edges. -/
private noncomputable def cycle : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2; 1 / 2, 0, 1 / 2]

/-- Uniform probability on the three cycle states. -/
private noncomputable def uniform : Fin 3 → ℝ := fun _ => 1 / 3

/-- The lazy directed cycle is stochastic. -/
private theorem cycle_stochastic : cycle ∈ rowStochastic ℝ (Fin 3) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [cycle]
  · intro x
    fin_cases x <;> norm_num [Fin.sum_univ_three, cycle]

/-- Uniform weights are stationary for the directed cycle. -/
private theorem cycle_stationary : Stationary cycle uniform := by
  funext x
  fin_cases x <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, uniform, cycle]

/-- Positive steps around the directed cycle reach every state. -/
private theorem cycle_connected :
    ∀ x y : Fin 3, Relation.ReflTransGen (fun a b => 0 < cycle a b) x y := by
  intro x y
  fin_cases x <;> fin_cases y
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by norm_num [cycle])
  · exact Relation.ReflTransGen.tail (b := 1)
      (Relation.ReflTransGen.single (by norm_num [cycle])) (by norm_num [cycle])
  · exact Relation.ReflTransGen.tail (b := 2)
      (Relation.ReflTransGen.single (by norm_num [cycle])) (by norm_num [cycle])
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by norm_num [cycle])
  · exact Relation.ReflTransGen.single (by norm_num [cycle])
  · exact Relation.ReflTransGen.tail (b := 0)
      (Relation.ReflTransGen.single (by norm_num [cycle])) (by norm_num [cycle])
  · exact Relation.ReflTransGen.refl

example : (1 : ℝ) ∉ spectrum ℝ (flat cycle) := by
  intro h
  obtain ⟨π, hπ⟩ := (one_mem_spectrum_flat_iff cycle cycle_stochastic cycle_connected).mp h
  have h01 := hπ.2.2 0 1
  norm_num [cycle] at h01
  linarith [hπ.1 0]

example : cycle ≠ reverse cycle uniform := by
  intro he
  have h : cycle 0 1 = reverse cycle uniform 0 1 := congrFun (congrFun he 0) 1
  norm_num [cycle, reverse, uniform] at h

example : flat (reverse cycle uniform) = flat cycle :=
  flat_reverse cycle uniform (fun _ => by norm_num [uniform])

example : flat cycle = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext x y
  fin_cases x <;> fin_cases y <;>
    norm_num [flat, cycle, Matrix.one_apply, Matrix.smul_apply]

example : reverse cycle uniform ∈ rowStochastic ℝ (Fin 3) :=
  Qatlib.Foundations.MarkovChains.ReverseKernel.reverse_stochastic cycle uniform cycle_stochastic
    (fun _ => by norm_num [uniform]) cycle_stationary

example : (flat cycle).PosSemidef := by
  apply flat_posSemidef_of_half_le_diag cycle cycle_stochastic
  intro x
  fin_cases x <;> norm_num [cycle]

example : spectrum ℝ (flat cycle) ⊆ Set.Icc 0 1 := by
  apply spectrum_flat_subset_of_half_le_diag cycle cycle_stochastic
  intro x
  fin_cases x <;> norm_num [cycle]

example : flat cycle *ᵥ (fun x => Real.sqrt (uniform x)) =
    (1 / 2 : ℝ) • (fun x => Real.sqrt (uniform x)) := by
  apply (flat_mulVec_sqrt_weight_eq_smul_iff cycle cycle_stochastic uniform
    (fun _ => by norm_num [uniform]) _).mpr
  intro x
  fin_cases x <;> norm_num [Fin.sum_univ_three, cycle, reverse, uniform]

/-- A symmetric matrix whose positive fixed vector is nonconstant. -/
private noncomputable def weightedMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 4; 1 / 4, 7 / 8]

/-- The positive fixed vector used to form the stochastic change of coordinates. -/
private def weights : Fin 2 → ℝ := ![1, 2]

/-- The fixed vector has positive coordinates. -/
private theorem weights_pos (x : Fin 2) : 0 < weights x := by
  fin_cases x <;> norm_num [weights]

/-- The symmetric matrix has nonnegative entries. -/
private theorem weightedMatrix_nonneg (x y : Fin 2) : 0 ≤ weightedMatrix x y := by
  fin_cases x <;> fin_cases y <;> norm_num [weightedMatrix]

/-- The positive fixed vector really has eigenvalue one. -/
private theorem weightedMatrix_fixed : weightedMatrix *ᵥ weights = weights := by
  funext x
  fin_cases x <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, weights, weightedMatrix]

/-- The weighted matrix is symmetric. -/
private theorem weightedMatrix_symmetric : weightedMatrixᵀ = weightedMatrix := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [Matrix.transpose_apply, weightedMatrix]

example : kernelOfPositiveEigenvector weightedMatrix weights ∈ rowStochastic ℝ (Fin 2) :=
  kernelOfPositiveEigenvector_mem_rowStochastic _ _ weightedMatrix_nonneg weights_pos
    weightedMatrix_fixed

example : flat (kernelOfPositiveEigenvector weightedMatrix weights) = weightedMatrix :=
  flat_kernelOfPositiveEigenvector _ _ weightedMatrix_symmetric weightedMatrix_nonneg weights_pos

example : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (∀ x, ‖WithLp.toLp 2 (A x)‖ = 1) ∧
    ∀ x y, A x y * A y x = weightedMatrix x y :=
  exists_unit_row_factor_of_positive_fixed_vector _ _ weightedMatrix_symmetric weightedMatrix_nonneg
    weights_pos weightedMatrix_fixed
