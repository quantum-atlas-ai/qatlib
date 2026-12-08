/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GaussSumEst02.MainResults.ControlledGaussReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.GaussSumEst02.MainResults.Source
open Qatlib.Papers.GaussSumEst02.MainResults

/-! A strict consumer checks the no-step reference projection and a three-call budget. -/

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

example (χ : MultChar K) (hnt : χ.IsNontrivial) :
    phaseProjectionProb (phaseReference χ 1) (phaseReference χ 1) = 1 := by
  rw [phaseProjectionProb, phase_reference_overlap χ hnt]
  norm_num

example (χ : MultChar K)
    (e : Qatlib.Papers.GaussSumEst02.MainResults.Source.AddChar K) (β : K) :
    GateCount (repeatedGaussWord χ e β 3) = 6 :=
  repeated_gauss_gate_count χ e β 3

#check gauss_fourier_unitary
#check gauss_correction_unitary
#check normalized_phase_reference
#check controlled_gauss_phase_readout
