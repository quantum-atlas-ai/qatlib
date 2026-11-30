/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QInspired25.MainResults.CommutingHadamards
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.QInspired25

example : NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) •
    averageProjector ([1, 0] : List ℂ)) = -1 := by
  have h := exp_average_projector ([1, 0] : List ℂ) (by simp)
    (by simp [List.pairwise_cons]) (by intro P hP; simp at hP; rcases hP with (rfl | rfl) <;> simp)
  norm_num at h ⊢
  exact h
