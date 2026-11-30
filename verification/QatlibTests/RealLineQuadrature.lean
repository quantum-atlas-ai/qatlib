/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.L2Dynamics.UnboundedOps

set_option warningAsError true

open Qatlib.Foundations.L2Dynamics.UnboundedOps

example : IsSelfAdjoint (coordinateOperator 1) := coordinate_selfAdjoint 1

example : IsSelfAdjoint momentum := momentum_selfAdjoint

example (f : SchwartzMap ℝ ℂ) :
    momentum ⟨embedSchwartz f, embedSchwartz_mem_momentum f⟩ =
      embedSchwartz ((-Complex.I / 2) • SchwartzMap.derivCLM ℂ ℂ f) :=
  momentum_schwartz f

example (f : momentum.domain) :
    momentum f = 0 ↔ coordinateOperator Real.pi ⟨fourierWave (f : Wave), f.property⟩ = 0 :=
  momentum_homogeneous f
