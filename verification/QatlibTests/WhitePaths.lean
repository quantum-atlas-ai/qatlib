/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.GraphDecomp.WhitePaths
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin

open Qatlib.Foundations.GraphDecomp

private def exampleEdge (u v : Fin 3) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 0)

private def exampleTrace : DFSIntervals exampleEdge where
  discover := ![0, 1, 3]
  finish := ![5, 2, 4]
  discover_lt_finish := by decide
  nested := by decide
  checked_target := by
    change ∀ u v : Fin 3, exampleEdge u v → ![0, 1, 3] v < ![5, 2, 4] u
    unfold exampleEdge
    decide

example : (0 : Fin 3) ∈ exampleTrace.stackAt (exampleTrace.discover 2) := by
  apply DFSIntervals.mem_stackAt_of_whiteWalk
  exact .snoc (.nil 0) (by unfold exampleEdge; decide)
    (by unfold DFSIntervals.InitiallyWhite; decide)

example : exampleEdge 1 0 ∧ exampleEdge 0 2 ∧
    exampleTrace.discover 1 < exampleTrace.discover 2 ∧
    ¬ exampleTrace.ContainsInterval 1 2 := by
  unfold exampleEdge DFSIntervals.ContainsInterval
  decide
