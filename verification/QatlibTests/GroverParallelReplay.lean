/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GroverAES15.ReplayResources.ParallelReplay

open Qatlib.Papers.GroverAES15.ReplayResources

namespace QatlibTests.GroverParallelReplay

private def layers : List (List Bool) := [[true, false], [true]]

/-- Three copies of a two-layer computation with three operation occurrences per copy use
18 occurrences, four layers, and 13 wires when each lane is allocated four wires. -/
theorem three_lane_replay :
    scheduleCost (fun _ : Fin 3 × Bool => 1) (replayLayers 3 Bool.not layers) = 18 ∧
      (replayLayers 3 Bool.not layers).length = 4 ∧
      Fintype.card (ReplayWire 3 4) = 13 := by
  refine ⟨?_, ?_, replay_width 3 4⟩
  · exact replay_cost 3 Bool.not (fun _ => 1) (fun _ => rfl) layers
  · exact replay_depth 3 Bool.not layers

end QatlibTests.GroverParallelReplay
