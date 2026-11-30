/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ThermalRate98.MainResults.AbelRate
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Filter MeasureTheory Set
open scoped Topology
open Qatlib.Papers.ThermalRate98.MainResults

example :
    (∫ t in Ioi (0 : ℝ), Complex.exp (((-1 : ℂ) + Complex.I) * t)).re = 1 / 2 := by
  have h := damped_phase_real 1 1 (by norm_num)
  norm_num at h ⊢
  simpa using h

example (h : Fin 2 → ℂ) (hh : ∀ j, (h j).im = 0) :
    Tendsto (abelThermalRate 1 1 1 (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (Matrix.diagonal h)) (𝓝[>] 0) (𝓝 0) :=
  abel_thermal_rate_tendsto_zero 1 1 1 0 Matrix.isHermitian_zero h hh (by norm_num)
