/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SortDistinct01.MainResults.HilbertStepBounds
import Qatlib.Papers.SortDistinct01.MainResults.TruncatedMatrix
import Qatlib.Papers.AdversarySrch07.AdversarySdp.HalfHilbert

/-!
# Consumer checks for the finite Hilbert estimate

A consumer bounds the signed form for arbitrary real vectors and can use each
paper reduction with the regrouping and squared-norm hypotheses.
-/

open Qatlib.Foundations.SpectralForms.HilbertBounds
open Qatlib.Papers.SortDistinct01.MainResults.Hilbert

example (m : ℕ) (x y : Fin m → ℝ) :
    |∑ i : Fin m, ∑ j : Fin m, x i * (1 / ((i : ℝ) + (j : ℝ) + 1)) * y j| ≤
      Real.pi * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ j, y j ^ 2) :=
  hilbert_bilinear_norm m x y

#check ordered_step_bound_of_regrouping
#check sorting_step_bound_of_regrouping
#check distinctness_step_bound_of_regrouping

open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AdversarySrch07.AdversarySdp

example (n : ℕ) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (orderedSearchMatrix n)‖ ≤ Real.pi := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact ordered_search_matrix_norm_le n

example (n : ℕ) : ‖Real.pi⁻¹ • halfHilbert (n / 2)‖ ≤ 1 :=
  normalized_half_hilbert_le_one (n / 2)

example : orderedSearchMatrix 2 1 1 = 0 := by norm_num [orderedSearchMatrix]
example : halfHilbert 2 0 1 = (1 / 2 : ℂ) := by norm_num [halfHilbert]
