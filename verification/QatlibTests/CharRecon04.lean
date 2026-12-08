/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CharRecon04.PhaseOverlap.TensorSamples

open Qatlib.Papers.CharRecon04

example (w : Fin 3 → ℝ) :
    |(∑ x : Fin 2 → Fin 3, ∏ i, w (x i)) / (Fintype.card (Fin 3) : ℝ) ^ 2| =
      |(∑ x, w x) / (Fintype.card (Fin 3) : ℝ)| ^ 2 :=
  tensor_overlap_eq_power w 2
