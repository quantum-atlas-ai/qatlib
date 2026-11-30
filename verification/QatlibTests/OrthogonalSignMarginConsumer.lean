/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.QRAM.SignedReadout.OrthogonalSignMargin

open Qatlib.Concepts.QRAM.SignedReadout
open Qatlib.Foundations.QramData.SquaredNormTree (Address)
open Qatlib.Concepts.QRAM.SignedReadout
open scoped BigOperators

-- A retained contrast below the margin gives the sign on the same measured address.
example {depth : ℕ} (state : Address depth → ℝ) (hs : ∑ i, state i ^ 2 = 1)
    (basis : List (Address depth)) (hb : basis ≠ []) (i : Address depth)
    (hi : 0 < frequency basis i) (estimate : ℝ)
    (herr : |estimate - state i * Real.sqrt (frequency basis i)| <
      |state i| * Real.sqrt (frequency basis i)) :
    (0 < estimate ↔ 0 < state i) ∧ (estimate < 0 ↔ state i < 0) := by
  apply sign_of_empirical_contrast state hs basis hb i hi estimate
  simpa only [empirical_port_contrast state hs basis hb i] using herr
