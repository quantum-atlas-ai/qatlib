/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FermionicSim00.MainResults.CorrelationSampling

set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.FermionicSim00.MainResults
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-- The imaginary correlation of branches differing by phase i has readout mean +1. -/
theorem imaginaryCorrelationReadout :
    let u : QState (Reg 0) := fun _ => 1
    let v : QState (Reg 0) := fun _ => Complex.I
    ∀ (hu : Normalized u) (hv : Normalized v),
      (outcomeLaw true u v hu hv).expect eigenvalue = 1 := by
  intro u v hu hv
  rw [outcomeLaw_mean]
  simp [quadrature, inner_apply, u, v]
