/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PolynomialInt15.MainResults.ReadoutDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.PolynomialInt15
open scoped BigOperators

private def states (_ : Fin 2) (_ : Fin 1) : ℂ := 1

private def rows (c : Fin 2) (_ : Fin 1) (_ : Fin 1) : ℂ := if c = 0 then 1 else 0

example :
    uniformReadoutSuccess states rows ≤ (Fintype.card (Fin 1) : ℝ) / Fintype.card (Fin 2) ∧
    uniformReadoutSuccess states rows = 1 / 2 ∧
    (Fintype.card (Fin 1) : ℝ) / Fintype.card (Fin 2) = 1 / 2 := by
  have hstates : ∀ c, ∑ j, ‖states c j‖ ^ 2 = 1 := by
    intro c
    norm_num [states]
  have hrows : ∀ j, ∑ c, ∑ a, ‖rows c a j‖ ^ 2 = 1 := by
    intro j
    norm_num [Fin.sum_univ_two, rows]
  refine ⟨uniform_readout_success_le_dimension states rows hstates hrows, ?_, ?_⟩
  · unfold uniformReadoutSuccess
    rw [Fin.sum_univ_two]
    norm_num [states, rows]
  · norm_num
