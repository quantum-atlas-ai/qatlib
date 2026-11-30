/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.BooleanFourier.Hypercontract.SixthMoment

set_option warningAsError true

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.Hypercontract

example (f : SignCube (Fin 3) → ℝ)
    (h : ∀ s : Finset (Fin 3), 2 < s.card → coefficient f s = 0) :
    uniformMean (fun x => f x ^ 6) ≤
      ((5 : ℝ) ^ (2 : ℕ) * uniformMean (fun x => f x ^ 2)) ^ 3 :=
  sixthMoment_le_of_degree f h

example (f : SignCube (Fin 3) → ℝ)
    (h : ∀ s : Finset (Fin 3), 2 < s.card → coefficient f s = 0) :
    uniformMean (fun x => f x ^ 2) ≤
      ((5 : ℝ) ^ (2 : ℕ)) ^ 3 * uniformMean (fun x => |f x|) ^ 2 :=
  meanSquare_le_absMean_sq f h

example (f : SignCube (Fin 3) → ℝ)
    (h : ∀ s : Finset (Fin 3), 2 < s.card → coefficient f s = 0)
    (hv : 0 < uniformVariance f) :
    1 / (16 * ((5 : ℝ) ^ (2 : ℕ)) ^ 3) ≤
      thresholdFraction f
        (uniformMean f + uniformMean (fun x => |f x - uniformMean f|) / 4) :=
  fraction_above_mean_ge_of_degree f h hv
