/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GraphQLS26.FeatureRuntime

set_option warningAsError true

open Qatlib.Papers.GraphQLS26

example (n logN logLogN s κ : ℝ) (hlog : 0 < logN) (hs : 0 < s) (hκ : 0 < κ) :
    1 < classicalProfile n s κ logLogN / hhlProfile logN s κ ↔
      s * κ ^ 2 * Real.sqrt κ < n * logLogN / logN ^ 2 :=
  hhl_threshold n logN logLogN s κ hlog hs hκ

example (shot : ℕ) (input solve feature : ℝ) :
    readoutTime shot input solve feature = shot * (input + solve + feature) := rfl
