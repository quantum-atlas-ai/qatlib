/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.HspRecovery.ContinuousHspGrid
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Concepts.HspRecovery.ContinuousHspGrid
open scoped BigOperators

namespace QatlibTests.ContinuousHspGridRegression

private def point : RealPoint (Fin 1) := fun _ => 5
private def frequency : CyclicGrid (Fin 1) 4 := fun _ => 1
private def signal : CyclicGrid (Fin 1) 4 → ℂ := fun _ => 1

example : dist point (gridPoint 2 (cellIndex (q := 4) 2 point)) ≤ 2 := by
  apply cell_dist_le 2 (by norm_num)
  exact cell_index_bounds 2 (by norm_num) point (fun _ => by norm_num [point])

example : fourierBin signal frequency = 0 := by
  apply exact_grid_period_bin_zero signal frequency frequency (fun _ => rfl)
  intro h
  simp only [dualPhase, Fin.prod_univ_one, frequency, one_mul] at h
  have h1 : ZMod.stdAddChar (-1 : ZMod 4) = ZMod.stdAddChar (0 : ZMod 4) := by
    simpa only [AddChar.map_zero_eq_one] using h
  exact (show (-1 : ZMod 4) ≠ 0 by decide) (ZMod.injective_stdAddChar h1)

example : (∑ k : CyclicGrid (Fin 1) 4, binWeight signal k) = 1 := by
  rw [sum_bin_weight]
  have hc : Fintype.card (CyclicGrid (Fin 1) 4) = 4 := by
    simp [CyclicGrid, Fintype.card_pi, ZMod.card]
  norm_num [signal, Finset.sum_const, hc]

end QatlibTests.ContinuousHspGridRegression
