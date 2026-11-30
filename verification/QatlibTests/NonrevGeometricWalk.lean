/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonrevMarkov25.GeometricWalk.GeometricReversal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Geometric rescaling with unequal eigenvector entries

A two-state kernel has unequal off-diagonal probabilities and a positive eigenvector
with coordinates two and one. Its geometric rescaling recovers the two original
off-diagonal entries.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Papers.NonrevMarkov25.GroupSpectrum
open Qatlib.Papers.NonrevMarkov25.GeometricWalk
open Qatlib.Foundations.MarkovChains.ReverseKernel (flat)

noncomputable section

/-- A transition matrix with different probabilities for the two directions. -/
private def twoStateEntry (i j : Bool) : ℝ :=
  if i then 1 / 2 else if j then 1 / 8 else 7 / 8

/-- The asymmetric two-state transition kernel. -/
private def twoStateKernel : RowKernel Bool where
  transition := twoStateEntry
  nonnegative i j := by cases i <;> cases j <;> norm_num [twoStateEntry]
  rows i := by cases i <;> norm_num [Fintype.sum_bool, twoStateEntry]

/-- The positive right eigenvector for the flat discriminant. -/
private def weights (i : Bool) : ℝ := if i then 1 else 2

/-- Both flat off-diagonal entries equal one quarter. -/
private theorem flat_offdiag_pair :
    flatMatrix twoStateKernel false true = 1 / 4 ∧
      flatMatrix twoStateKernel true false = 1 / 4 := by
  have hs : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    convert Real.sqrt_sq (show 0 ≤ (1 / 4 : ℝ) by norm_num) using 1
    norm_num
  constructor
  · change Real.sqrt ((1 / 8 : ℝ) * (1 / 2)) = _
    rw [show (1 / 8 : ℝ) * (1 / 2) = 1 / 16 by norm_num, hs]
  · change Real.sqrt ((1 / 2 : ℝ) * (1 / 8)) = _
    rw [show (1 / 2 : ℝ) * (1 / 8) = 1 / 16 by norm_num, hs]

/-- The flat diagonals equal the corresponding holding probabilities. -/
private theorem flat_diagonal_pair :
    flatMatrix twoStateKernel false false = 7 / 8 ∧
      flatMatrix twoStateKernel true true = 1 / 2 := by
  constructor
  · change Real.sqrt ((7 / 8 : ℝ) * (7 / 8)) = _
    rw [← pow_two, Real.sqrt_sq (by norm_num)]
  · change Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = _
    rw [← pow_two, Real.sqrt_sq (by norm_num)]

/-- The unequal coordinate weights satisfy the actual flat eigenvector equation. -/
private theorem weights_eigen : (flatMatrix twoStateKernel).mulVec weights = fun i => 1 * weights i := by
  funext i
  cases i <;> norm_num [Matrix.mulVec, dotProduct, Fintype.sum_bool,
    weights, flat_diagonal_pair.1, flat_diagonal_pair.2, flat_offdiag_pair.1, flat_offdiag_pair.2]

/-- Rescaling a genuine positive eigenpair recovers both nonzero off-diagonal probabilities. -/
example :
    let Q := geometricRowKernel twoStateKernel 1 (by norm_num) weights
      (fun i => by cases i <;> norm_num [weights]) weights_eigen
    Q.transition false true = 1 / 8 ∧ Q.transition true false = 1 / 2 := by
  change geometricMatrix twoStateKernel 1 weights false true = 1 / 8 ∧
    geometricMatrix twoStateKernel 1 weights true false = 1 / 2
  norm_num [geometricMatrix, weights, flat_offdiag_pair.1, flat_offdiag_pair.2]
