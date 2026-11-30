/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QMetropolis11.GibbsMixing.ExactGridMixing

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Concepts.GibbsMetropolis.RationalBath
open Qatlib.Papers.QMetropolis11.AcceptanceCoin.PhaseEstimationPOVM
open Qatlib.Papers.QMetropolis11.GibbsMixing

private def labels : Fin 2 ↪ Fin (2 ^ 1) := Function.Embedding.refl (Fin 2)

/-- A nonzero one-bit phase has its nonzero on-grid readout with certainty. -/
example : qpeAmplitude ((1 : ℝ) / 2) 1 (1 : Fin (2 ^ 1)) = 1 := by
  simpa using qpeAmplitude_on_grid 1 1 1

/-- For the two energies zero and one, the uphill move at inverse temperature
log two has probability one fourth, including the proposal probability. -/
example : cyclicProposalKernel (gridEnergy labels 1) (Real.log 2) (0 : Fin 2) 1 = 1 / 4 := by
  rw [cyclicProposalKernel_eq_thermal,
    thermalKernel_offdiag 2 _ _ (by decide : (0 : Fin 2) ≠ 1)]
  have hE : gridEnergy labels 1 (1 : Fin 2) - gridEnergy labels 1 (0 : Fin 2) = 1 := by
    norm_num [gridEnergy, labels]
  simp only [thermalAcceptance, hE, mul_one]
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The same two-state update preserves its Gibbs density. -/
example (β : ℝ) :
    let E := gridEnergy labels 1
    onGridUpdate E β (diagonalGibbsDensity 2 (by decide) E β) =
      diagonalGibbsDensity 2 (by decide) E β :=
  onGridUpdate_stationary (by decide) _ β
