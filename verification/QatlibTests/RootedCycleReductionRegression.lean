/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PathCycle26.MainResults.RootedCycleReduction

open Qatlib.Papers.PathCycle26.MainResults (DirWalk DirPathExact)
open Qatlib.Papers.PathCycle26.MainResults (redirectIntoSink rootedCycle_iff_sinkPath)

set_option autoImplicit false
set_option warningAsError true

private def triangle (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

example : DirPathExact (redirectIntoSink triangle 0) (some 0) none 3 := by
  apply (rootedCycle_iff_sinkPath triangle 0 2).mp
  have h01 : triangle 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : triangle 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨2, .cons h01 (.cons h12 (.nil 2)), ?_, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  change ([0, 1, 2] : List (Fin 3)).Nodup
  decide
