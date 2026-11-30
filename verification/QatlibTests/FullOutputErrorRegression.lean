/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SlowHamSim26.Amplification.FullOutputError
import Mathlib.Tactic.NormNum

open Qatlib.Concepts.CoherentSim.ResetDiscard (ObliviousAmplitudeAmplification)
open Qatlib.Papers.SlowHamSim26.Amplification (oblivious_amplification_doubled_block_error)

set_option autoImplicit false
set_option warningAsError true

example : ‖ObliviousAmplitudeAmplification (1 : ℂ) 1 * 1 - 1‖ ≤
    2 * ‖2 * ((1 : ℂ) * 1 * 1) - 1‖ :=
  oblivious_amplification_doubled_block_error (1 : ℂ) 1 1 (IsStarProjection.one ℂ) (one_mem _)
    (one_mul _) (by simp)

example : ‖ObliviousAmplitudeAmplification (1 : ℂ) 1 * 1 - 1‖ = 2 := by
  norm_num [ObliviousAmplitudeAmplification, show (-1 : ℂ) - 1 = -(2 : ℂ) by norm_num]
