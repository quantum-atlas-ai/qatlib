/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.ReflectAgents.ClassicalAgent

open Qatlib.Concepts.ReflectAgents

private def deterministicKernel : ClassicalColumnKernel (Fin 1) :=
  constantColumnKernel (fun _ => 1) (fun _ => zero_le_one) (by simp)

example : acceptedBy deterministicKernel (fun _ => true) 0 1 0 = 1 := by
  simp [acceptedBy, acceptedTransition, deterministicKernel, constantColumnKernel]

example : rejectionSurvival deterministicKernel (fun _ => true) 1 0 = 0 := by
  simp [rejectionSurvival, rejectedTransition]
