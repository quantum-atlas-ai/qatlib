/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GenHidShift05.FiberStats.FiberPgmBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.GenHidShift05

private def fibers (_ : Fin 1) (w : Fin 2) : ℕ := if w = 0 then 4 else 0

example : (1 / 2 : ℝ) ≤ fiberPgmSuccess fibers 4 ∧
    fiberPgmSuccess fibers 4 ≤ 2 ∧ fiberPgmSuccess fibers 4 = 1 / 2 := by
  have hmass : (0 : ℝ) < 4 := by norm_num
  have hlarge : (1 / 2 : ℝ) * (Fintype.card (Fin 1) * Fintype.card (Fin 2)) ≤
      fiberAboveCount fibers 4 := by
    norm_num [fiberAboveCount, fibers, Fin.sum_univ_two]
  have hrows (x : Fin 1) : (∑ w, (fibers x w : ℝ)) = 4 := by
    norm_num [fibers, Fin.sum_univ_two]
  have hlower := fiber_pgm_success_ge fibers 4 (1 / 2) 4 hmass (by norm_num) hlarge
  have hupper := fiber_pgm_success_le fibers 4 hmass hrows
  refine ⟨?_, ?_, ?_⟩
  · convert hlower using 1
    norm_num
  · convert hupper using 1
    norm_num
  · have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [fiberPgmSuccess, fiberRootSum, fibers, Fin.sum_univ_two, h4]

/-- Two equally populated fibers give a row total of eight. -/
private def uniformFibers (_ : Fin 1) (_ : Fin 2) : ℕ := 4

example : fiberPgmSuccess uniformFibers 8 ≤ 1 ∧ fiberPgmSuccess uniformFibers 8 = 1 := by
  have hrows (x : Fin 1) : (∑ w, (uniformFibers x w : ℝ)) = 8 := by
    norm_num [uniformFibers, Fin.sum_univ_two]
  have hupper := fiber_pgm_success_le_min uniformFibers 8 (by norm_num) hrows
  refine ⟨hupper.trans (min_le_left _ _), ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [fiberPgmSuccess, fiberRootSum, uniformFibers, Fin.sum_univ_two, h4]
