/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.SymplecticMath.MomentGeometry

open Qatlib.Foundations.SymplecticMath
open scoped Matrix

example (x : Fin 2 → ℝ) :
    weightedPhaseMean (fun _ : Fin 1 => 1) (fun _ => x) = x := by
  simp [weightedPhaseMean]

example (S : Matrix (Fin 2) (Fin 2) ℝ)
    (weight : Fin 3 → ℝ) (points : Fin 3 → Fin 2 → ℝ) :
    centeredPhaseCovariance weight (fun z => S *ᵥ points z) =
      S * centeredPhaseCovariance weight points * Sᵀ :=
  centeredPhaseCovariance_mulVec S weight points
