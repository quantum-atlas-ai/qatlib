/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TutteEmbed23.GroundedSystem

set_option warningAsError true

open Qatlib.Papers.TutteEmbed23
open Matrix

example (x : Fin 2 → ℝ) (boundary : Fin 3 → ℝ) :
    Sum.elim x boundary (.inr 1) = boundary 1 :=
  stitched_boundary x boundary 1

example (G : SimpleGraph (Fin 2 ⊕ Fin 3)) [DecidableRel G.Adj] (hG : G.Connected)
    (x : Fin 2 → ℝ) (hx : groundedMatrix G *ᵥ x = 0) : x = 0 :=
  grounded_kernel_eq_zero G hG x hx
