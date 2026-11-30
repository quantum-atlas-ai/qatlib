/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SCWFPrep24.Numerics.SinusoidalWave

set_option warningAsError true

open Qatlib.Papers.SCWFPrep24

example :
    phaseCurrent firstAmplitude id (Real.pi / 2) +
      phaseCurrent secondAmplitude (fun y => -y) (Real.pi / 2) = -1 := by
  rw [printed_wave_current, Real.sin_pi_div_two]

example :
    phaseCurrent firstAmplitude (fun y => -y) (Real.pi / 2) +
      phaseCurrent secondAmplitude id (Real.pi / 2) = 1 := by
  rw [conjugate_wave_current, Real.sin_pi_div_two]
