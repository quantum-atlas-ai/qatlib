/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpectralSpar23.Readout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Qatlib.Foundations.WeightedEnergy.Forms
open Qatlib.Papers.SpectralSpar23.Readout

private def edge (w : ℝ) (hw : 0 ≤ w) : Network Bool Unit where
  tail _ := false
  head _ := true
  weight _ := w
  nonneg _ := hw

private def G : Network Bool Unit := edge 2 (by norm_num)
private def H : Network Bool Unit := edge 3 (by norm_num)

private theorem approximation : SpectralApprox G H (1 / 2) := by
  intro z
  constructor <;> norm_num [Network.energy, Network.form, Network.drop, G, H, edge] <;>
    nlinarith only [sq_nonneg (z false - z true)]

example : G.cutWeight id = 2 := by
  norm_num [Network.cutWeight, G, edge]

example (x : Bool → ℝ) : G.energyNorm ((fun v => (2 / 3 : ℝ) * x v) - x) ≤
    2 * (1 / 2) * G.energyNorm x := by
  refine solve_energy_error G H (by norm_num) le_rfl approximation (G.form x) x _ ?_ ?_
  · intro z
    rfl
  · intro z
    norm_num [Network.form, Network.drop, G, H, edge]
    ring

example : (20 : ℝ) / (1 / 2) ^ (2 : ℕ) ≤ Real.sqrt (80 * 20) / (1 / 2) := by
  apply sparse_solve_term_le <;> norm_num
