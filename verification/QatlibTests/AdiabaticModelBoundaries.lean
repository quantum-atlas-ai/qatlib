/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.AdiabaticPath02.MainResults.AzimuthalExtrema
import Qatlib.Papers.AdiabaticFail05.MainResults.PermutationFlux
import Qatlib.Papers.AdiabNoSign20.MainResults.RingBaseSpectrum

open Qatlib.Papers.AdiabNoSign20.MainResults
open Qatlib.Papers.AdiabaticPath02.MainResults
open Qatlib.Papers.AdiabaticPath02.MainResults.PathDefs

example : IsGreatest {μ : ℝ | Module.End.HasEigenvalue (ringBaseMatrix 2 3).toLin' μ} 3 :=
  two_layer_max_eigenvalue 3

example : IsGreatest {μ : ℝ | Module.End.HasEigenvalue (ringBaseMatrix 3 3).toLin' μ} 6 := by
  convert ring_base_max_eigenvalue 0 3 using 1
  norm_num

example (θ φ : ℝ) : V θ φ 1 ≤ V (Real.arccos (1/7)) (Real.pi/2) 1 :=
  terminal_max_at_any_azimuth (Real.pi/2) θ φ
