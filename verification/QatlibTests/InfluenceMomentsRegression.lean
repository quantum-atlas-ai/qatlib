/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpeedupStruct14.InfluenceMoments

set_option warningAsError true

open Qatlib.Papers.SpeedupStruct14

example (h : InfluenceBound 1) : InfluenceBound 2 :=
  influenceBound_one_iff_two.mp h

example (h : InfluenceBound 2) : InfluenceBound 1 :=
  influenceBound_one_iff_two.mpr h

example {n : ℕ} (f : Cube n → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (i : Fin n) :
    (influence 1 f i) ^ 2 ≤ influence 1 f i :=
  (influence_comparison f hf i).1.trans (influence_comparison f hf i).2
