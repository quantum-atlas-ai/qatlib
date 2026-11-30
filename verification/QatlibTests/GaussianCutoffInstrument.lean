/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.L2Dynamics.GaussianCuts
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Foundations.L2Dynamics.GaussianCuts

example : ‖squeezedResource 2 (by norm_num)‖ = 1 :=
  norm_squeezedResource 2 (by norm_num)

example {ι : Type*} [Fintype ι] [Nonempty ι] (ψ : ι → ℂ) (hψ : inputMass ψ = 1) :
    0 < inputMass (outcomeMap (fun _ => inverseKernel 0 1 1) true ψ) := by
  have h := inverse_postselection (fun _ : ι => 1) ψ (r := 0) (L := 1) (lo := 1)
    (hi := 1) (scale := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ => ⟨le_rfl, le_rfl⟩) hψ
  simpa using h.2.1
