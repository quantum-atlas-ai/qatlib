/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpectralMeas17.EndpointModes.WalkEndpoints
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Matrix
open Qatlib.Foundations.MatrixGeometry.LcuFrame
open Qatlib.Papers.SpectralMeas17

noncomputable section

example : walk (fun _ : Fin 1 => 1) (fun _ : Fin 1 => -(1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
    phi0 (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) =
      ((-1 : ℝ) : ℂ) • phi0 (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
  apply walk_signal_endpoint _ _ _ (-1)
  · norm_num
  · simp [Normalized]
  · simp
  · simp
  · simp [ham, Matrix.neg_mulVec]
  · norm_num

#check native_walk_endpoint
