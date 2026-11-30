/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QLSBeyondCond25.MainResults.EdgeStars
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Consumer checks for an augmented system with two overlapping row stars. -/

set_option warningAsError true

open Qatlib.Papers.QLSBeyondCond25.MainResults

namespace QatlibTests.QLSBeyondCond25EdgeStars

/-- Two copies of the equation x = 1, with the right-hand side negated. -/
private def augmented : Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ j => if j = 0 then 1 else -1

/-- Both column stars use both row coordinates. -/
private theorem augmented_degree (j : Fin 2) : columnDegree augmented j = 2 := by
  classical
  by_cases h : j = 0 <;> simp [columnDegree, augmented, h]

example : edgeDot (rowStar augmented 0) (columnStar augmented 1) = -1 / Real.sqrt 4 := by
  rw [rowStar_columnStar_dot]
  norm_num [weightedDegree, Fin.sum_univ_two, signedWeight, augmented_degree, augmented,
    mul_pow, Real.sq_sqrt]

example : (∑ j, (1 : ℝ) * edgeDot (rowStar augmented 0) (columnStar augmented j)) = 0 := by
  rw [rowStar_column_combination augmented (fun _ => 1) 0]
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, augmented]

example : edgeDot (columnStar augmented 0) (columnStar augmented 1) = 0 := by
  simpa using columnStar_dot augmented (fun j => by rw [augmented_degree]; decide) 0 1

example : (∑ i, ∑ j, ((3 : ℝ) * signedWeight augmented i j) ^ 2) ≤ 72 := by
  have h := witness_energy_bound augmented (fun _ => 3) (s := 2)
    (fun j => (augmented_degree j).le)
  norm_num [Fin.sum_univ_two, augmented] at h ⊢
  exact h

end QatlibTests.QLSBeyondCond25EdgeStars
