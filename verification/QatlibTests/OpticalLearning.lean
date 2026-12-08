/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.BosonDispOh24.Characteristic.PhaseSamples
import Qatlib.Papers.BosonDispOh24.Characteristic.Squeezing
import Qatlib.Papers.PhotonLearn25.PhotonicReadout.Transmission

open Qatlib.Papers.BosonDispOh24 Qatlib.Papers.PhotonLearn25

example {d : ℕ} (z : Fin d → ℂ) : bellPhase 0 z = 1 := by
  rw [bell_phase_eq]
  simp

example (r : ℝ) : 16 * Real.exp (-2 * r) ≤ 1 ↔ Real.log 16 / 2 ≤ r := by
  simpa using noise_budget_iff 16 1 r (by norm_num) (by norm_num)

example : (1 / 4 : ℝ) + (1 - 1 / 2) / (1 / 2) ≤ 1 ↔ False := by
  rw [noise_target_iff (1 / 2) (1 / 4) 1 (by norm_num) (by norm_num)]
  norm_num
