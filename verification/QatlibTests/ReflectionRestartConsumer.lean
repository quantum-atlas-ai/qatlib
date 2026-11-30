/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.ReflectAgents.NativeProcess.ReflectionRestart

open Matrix
open Qatlib.Concepts.ReflectAgents.NativeProcess
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath

-- One reflection trial turns a quarter of initial marked mass into certain success.
example {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) (ψ : QState I)
    (hn : Normalized ψ) (hp : MeasureProb ψ S = 1 / 4) :
    ProjectiveBranchMass (Projector S) true (trialWord S ψ *ᵥ ψ) = 1 := by
  rw [trial_success_probability S hn]
  norm_num [hp]

-- When success is impossible, both trials are still charged under a cap of two.
example (price : TrialPrice) : retryExpectedPrice price 0 2 = price.total + price.total := by
  simp [retryExpectedPrice, retrySurvival, two_mul]
