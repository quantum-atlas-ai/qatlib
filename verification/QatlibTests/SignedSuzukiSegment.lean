/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HamLCUSim12.FullSimulation.SignedSuzukiSegment

set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.HamLCUSim12.FullSimulation

/-- The two-node fourth-order segment with nodes 1 and 2 charges six underlying
exponentials per local term for the signed circuit. -/
theorem twoSignedSuzukiNodeCost (H : List (Matrix (Fin 2) (Fin 2) ℂ)) (t : ℝ) :
    segmentExponentialCount H 0 1 ![-(1 : ℝ) / 3, 4 / 3] ![1, 2] t = 6 * H.length := by
  rw [segment_exponential_count]
  · simp [Fin.sum_univ_two]
    ring
  · intro q
    fin_cases q <;> norm_num
