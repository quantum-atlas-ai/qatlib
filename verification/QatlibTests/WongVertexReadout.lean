/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.WongMultimark16.Search.FigureSevenQuotient

open Qatlib.Papers.WongMultimark16.FigureSevenGraph Qatlib.Foundations.PureStateMath
open scoped Matrix

example : MeasureProb (HamiltonianEvolution (hamiltonian (cycleMarking 5 (by decide)) (1/5)) 0
    *ᵥ uniformVertexState 5) (colorEvent (cycleMarking 5 (by decide)) 0) = 2 / 5 := by
  simpa using vertex_probability (by decide : 2 < 5) (cycleMarking 5 (by decide)) 0

example : MeasureProb (HamiltonianEvolution (hamiltonian (cycleMarking 5 (by decide)) (1/5))
    (Real.pi / 2 * Real.sqrt (5/2)) *ᵥ uniformVertexState 5)
    (colorEvent (cycleMarking 5 (by decide)) 0) = 1 := cycle_vertex_transfer_time 5 (by decide)
