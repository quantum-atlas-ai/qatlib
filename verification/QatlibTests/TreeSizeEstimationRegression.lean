/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TreeSizeEst17.MainResults.IncidenceSpaces
import Qatlib.Papers.TreeSizeEst17.MainResults.SpectralSize
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Consumer tests for tree-size estimation

The incidence spaces use a path with two ordinary edges and a nonzero auxiliary edge.
The spectral bounds are tested on a symmetric matrix with positive off-diagonal entries
and unequal ordinary and augmented root weights.
-/

set_option warningAsError true

open Qatlib.Papers.TreeSizeEst17.MainResults
open Matrix

example :
    EuclideanSpace.single (none : Option Bool) (1 : ℝ) ∈
      LinearMap.range (Matrix.toLpLin 2 2 (leftIncidence id false (3 / 4))) ⊔
        LinearMap.range (Matrix.toLpLin 2 2 (rightIncidence (fun _ : Bool => ()))) :=
  auxiliary_mem_sup_incidence_ranges id (fun _ : Bool => ()) false (by norm_num)

example :
    LinearMap.range (Matrix.toLpLin 2 2 (leftIncidence (id : Bool → Bool) false (3 / 4))) ⊓
      LinearMap.range (Matrix.toLpLin 2 2 (rightIncidence (fun _ : Bool => ()))) = ⊥ := by
  apply incidence_ranges_inf_eq_bot id (fun _ : Bool => ()) false (by norm_num)
  have firstStep : IncidenceStep (id : Bool → Bool) (fun _ => ()) (.inl false) (.inr ()) :=
    ⟨false, Or.inl ⟨rfl, rfl⟩⟩
  have secondStep : IncidenceStep (id : Bool → Bool) (fun _ => ()) (.inr ()) (.inl true) :=
    ⟨true, Or.inr ⟨rfl, rfl⟩⟩
  rintro (b | ⟨⟩)
  · cases b
    · exact .refl
    · exact (Relation.ReflTransGen.single firstStep).tail secondStep
  · exact .single firstStep

example :
    (leftIncidence (id : Bool → Bool) false (3 / 4))ᵀ *
      rightIncidence (fun _ : Bool => ()) = (fun _ _ => 1 : Matrix Bool Unit ℝ) := by
  rw [transpose_leftIncidence_mul_rightIncidence]
  ext i j
  cases j
  simp [adjacencyBlock]

/-- The two-by-two comparison matrix has an off-root correction of two, the length of
the path from the root to the other vertex on the left side. -/
private noncomputable def comparisonMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 then (if j = 0 then 25 / 9 else 20 / 9)
    else if j = 0 then 20 / 9 else 34 / 9

/-- The root weight differs from the ordinary degree weight for the two-edge path. -/
private theorem path_weight (i : Fin 2) :
    augmentedDegreeWeight (fun _ => 1) 0 (4 / 3) i = if i = 0 then 5 / 4 else 1 := by
  fin_cases i
  · simp only [augmentedDegreeWeight]
    exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  · norm_num [augmentedDegreeWeight]

example :
    32 / 9 ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) comparisonMatrix‖ ∧
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) comparisonMatrix‖ ≤ 68 / 9 := by
  have hK : comparisonMatrix.IsHermitian := by
    change comparisonMatrixᴴ = comparisonMatrix
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [comparisonMatrix, Matrix.conjTranspose_apply]
  have h := spectral_size_bounds comparisonMatrix hK (fun _ => 1) 0
    (α := 4 / 3) (n := 2) (by norm_num) (by norm_num) (fun _ => le_rfl)
    (by
      intro i j
      rw [path_weight, path_weight]
      fin_cases i <;> fin_cases j <;> norm_num [comparisonMatrix])
    (by
      intro i j
      rw [path_weight, path_weight]
      fin_cases i <;> fin_cases j <;> norm_num [comparisonMatrix])
    (by
      intro i j h
      rw [path_weight, path_weight]
      rcases h with rfl | rfl
      · fin_cases j <;> norm_num [comparisonMatrix]
      · fin_cases i <;> norm_num [comparisonMatrix])
  norm_num [Fin.sum_univ_two] at h
  exact h

#print axioms auxiliary_mem_sup_incidence_ranges
#print axioms incidence_ranges_inf_eq_bot
#print axioms transpose_leftIncidence_mul_rightIncidence
#print axioms degree_entry_bounds
#print axioms spectral_norm_bounds_of_rank_one_comparison
#print axioms spectral_size_bounds
