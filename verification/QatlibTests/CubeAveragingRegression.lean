/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Influence26.CubeAveraging

set_option warningAsError true

open Qatlib.Papers.Influence26

example {n : ℕ} (j : Fin n) (f : Cube n → ℝ) :
    variance f = variance (average j f) + influence f j :=
  variance_average j f

example {n : ℕ} (f : Cube n → ℝ) (j : Fin n) :
    influence (toSigned f) j = zeroOneInfluence f j :=
  influence_to_signed f j

example {n : ℕ} (h : MeanIncrementEstimate n) (f : Cube n → ℝ) (d : ℝ)
    (hd : 1 ≤ d) (hv : 0 < variance f) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    (hrows : HasRows (Real.pi ^ 2 * d ^ 2) (toSigned f))
    (hL : totalIncrement (toSigned f) ≤ 4 * d ^ 2) :
    ∃ j : Fin n, (variance f / d) ^ 7 ≤ zeroOneInfluence f j :=
  zero_one_seventh_power_bound h f d hd hv hf hrows hL
