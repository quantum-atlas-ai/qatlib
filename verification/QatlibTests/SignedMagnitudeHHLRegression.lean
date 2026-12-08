/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LinearSystems09.SinEnvProgram.SignedMagnitudeReadout
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Matrix
open Qatlib.Papers.LinearSystems09.SinEnvProgram

example : magnitudePhase (fun _ : Fin 1 => (-1 : ℝ)) 0 = 1 / 4 := by
  norm_num [magnitudePhase]

example : spectralSigns (fun i : Fin 2 => if i = 0 then (-1 : ℝ) else 1) 0 0 = -1 := by
  norm_num [spectralSigns]

example : spectralSigns (fun i : Fin 2 => if i = 0 then (-1 : ℝ) else 1) 1 1 = 1 := by
  norm_num [spectralSigns]

#check signed_sine_envelope_solve_and_cost
#check signed_ideal_joint_solution
#check observable_readout_error
