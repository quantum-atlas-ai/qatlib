/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Completion26.SignCompletion

set_option warningAsError true

open Qatlib.Papers.Completion26

example {n : ℕ} (p : Cube n → ℝ) (F : Cube n → Bool)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hbad : disagreementMass p F ≤ variance p / 16) :
    3 * variance p / 8 ≤ covariance p F :=
  covariance_lower_of_completion p F hp hbad

example : signedBit false = (-1 : ℝ) := rfl
