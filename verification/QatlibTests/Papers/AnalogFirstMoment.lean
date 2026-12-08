/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.AnalogShadows23.FirstMoment

@[expose] public section

namespace QatlibTests.Papers.AnalogFirstMoment

open Qatlib.Papers.AnalogShadows23
open Qatlib.Foundations.FiniteStats.BornEstimator
open scoped BigOperators

/-- The first moment for the eight joint outcomes is the maximally mixed qubit. -/
theorem eight_outcome_moment (U : Matrix.unitaryGroup (Fin 2 × Fin 4) ℂ) :
    (∑ m, firstMomentTerm U 0 m) = (referenceDensity : MState (Fin 2)).M :=
  first_moment_eq U 0

end QatlibTests.Papers.AnalogFirstMoment
