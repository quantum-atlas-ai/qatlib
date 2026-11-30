/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumMatch21.ShiftCompare

set_option warningAsError true

open Qatlib.Papers.QuantumMatch21

example {n : ℕ} (k : Fin n) (text : Register n) :
    (rotationPerm k).symm (rotationPerm k text) = text :=
  (rotationPerm k).symm_apply_apply text

example {n : ℕ} (text : Register n) :
    controlledShifts 1 [true, false, true] text = rotate 5 text := by
  exact controlled_shifts_eq 1 [true, false, true] text

example {n m : ℕ} (hlen : m ≤ n) (text : Register n) (pattern : Register m)
    (k : Fin n) (hwindow : k.val + m ≤ n)
    (hmarked : ∀ i, (compareBasis hlen text pattern k).2.2 i = false) :
    (compareBasis hlen text pattern k).1 = k ∧ LinearMatch text pattern k hwindow :=
  readout_of_marked_window hlen text pattern k hwindow hmarked
