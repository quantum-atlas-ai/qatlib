/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OneShotLDPC23.MainResults.SyndromeSupport

set_option warningAsError true

open Qatlib.Papers.OneShotLDPC23

private def noise (v : Fin 2) (c : Fin 3) : Bool :=
  decide (v = 0 ∧ c.val < 2)

example : (vertexNoiseSupport noise).card = 1 ∧ checkNoiseWeight noise = 2 := by
  decide

example : (vertexNoiseSupport noise).card ≤ checkNoiseWeight noise ∧
    checkNoiseWeight noise ≤ 3 * (vertexNoiseSupport noise).card :=
  vertex_support_bounds noise (r := 3) (by intro v; decide)
