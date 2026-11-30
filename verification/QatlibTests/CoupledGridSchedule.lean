/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSystemSim96.MainResults.CoupledGridSchedule

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Papers.QSystemSim96.MainResults

/-! A strict consumer checks the empty schedule's logical readout and gate count. -/

example (a : QState (Reg 1)) (event : Finset (Reg 1)) :
    MeasureProb (encodeGrid (Function.Embedding.refl (Reg 1))
      (coupledScheduleState (basis := Function.Embedding.refl (Reg 1)) (r := 2) [] a))
      (event.map (Function.Embedding.refl (Reg 1))) = MeasureProb a event :=
  measure_encoded_grid _ a event

example :
    GateCount (reflectionCompile
      (coupledScheduleWord (basis := Function.Embedding.refl (Reg 1)) (r := 2) [])) = 0 :=
  coupled_schedule_resources []

#check run_coupled_slice
#check coupled_grid_simulation
