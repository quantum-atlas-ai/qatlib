/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumPCA14.FeatureReadout.GridReadout

/-!
# Grid readout consumer

The two-level density has eigenvalues `3/4` and `1/4`. The eight-point phase grid
assigns them distinct labels, and the bounded batch retains its leading component.
-/

set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Papers.QuantumPCA14.FeatureReadout
open Qatlib.Papers.QuantumPCA14.FeatureReadout
open scoped BigOperators

/-- The two eigenvalues in decreasing order. -/
private noncomputable def eigenvalues : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- The label of each negative half-eigenvalue modulo one. -/
private def gridLabels : Fin 2 → Fin 8 := ![5, 7]

/-- The data state in its computational eigenbasis. -/
private noncomputable def density : Operator 2 := spectralState 1 eigenvalues

/-- Each eigenspace produces its specified exact grid phase. -/
private theorem phase_spec (j : Fin 2) :
    ∃ q : ℤ, -eigenvalues j / 2 = ((gridLabels j).val : ℝ) / 8 + (q : ℝ) := by
  refine ⟨-1, ?_⟩
  fin_cases j <;> norm_num [eigenvalues, gridLabels]

/-- The first label is not shared by the second eigenspace. -/
private theorem first_label (j : Fin 2) (h : gridLabels j = gridLabels 0) : j = 0 := by
  fin_cases j
  · rfl
  · have hval := congrArg Fin.val h
    norm_num [gridLabels] at hval

/-- The spectral mixture used by the batch is a density operator. -/
private theorem density_valid : IsDensityOperator density := by
  apply spectralState_density 1 eigenvalues (Matrix.unitaryGroup (Fin 2) ℂ).one_mem
  · intro j
    fin_cases j <;> norm_num [eigenvalues]
  · norm_num [Fin.sum_univ_two, eigenvalues]

example : branchTotal eigenvalues (gridLabels 0) = 3 / 4 := by
  exact (isolated_grid_branch (by decide) eigenvalues gridLabels 0 phase_spec first_label).1

example :
    let n := gridCopiesPerStep 8 (1 / 2) (1 / 4)
    let m := gridReadoutTrials (1 / 2) (1 / 8)
    7 / 8 ≤ (Matrix.trace
      (firstMatchingBranch (dataBlock (gridLabels 0) (copyQPEOutput 2 8 n density)) m)).re := by
  have h := grid_isolated_readout (by decide : 2 ≤ 8) density 1 eigenvalues density_valid
    (Matrix.unitaryGroup (Fin 2) ℂ).one_mem rfl gridLabels 0 phase_spec first_label
    (1 / 2) (1 / 4) (1 / 8) (by norm_num) (by norm_num [eigenvalues])
    (by norm_num) (by norm_num) (by norm_num)
  linarith [h.1]

#print axioms grid_isolated_readout
