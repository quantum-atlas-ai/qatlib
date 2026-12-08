/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.AdiabBounds06.MainResults.SearchGapIntegral
import Qatlib.Papers.AdiabaticEvol00.MainResults.AvoidedCrossing

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.AdiabPower02.GapExamples
open Qatlib.Papers.AdiabBounds06.MainResults
open Qatlib.Papers.AdiabaticEvol00.MainResults

example : (∫ s in (0 : ℝ)..1, 1 / searchGap 4 s ^ 3) = 4 :=
  integral_inv_cube_search_gap (by norm_num)

example : IsLeast (crossingGap 0 '' Set.Icc 0 1) 0 := by
  simpa using isLeast_crossing_gap (show (0 : ℝ) ≤ 0 from le_rfl)

example : ∃ s ∈ Set.Icc (0 : ℝ) 1, crossingGap (1 / 100) s < 1 / 100 :=
  exists_crossing_gap_lt (by norm_num)

example : (1 / 2 : ℝ) ∈ spectrum ℝ (crossingMatrix 0 (1 / 2)) := by
  rw [mem_crossing_spectrum_iff]
  left
  norm_num [crossingGap]
