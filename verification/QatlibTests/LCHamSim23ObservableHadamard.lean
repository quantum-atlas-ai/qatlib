/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LCHamSim23.TimeOrdered.ObservableHadamard

/-! Strict ordinary-module consumer for the LCHS observable readout. -/

open Qatlib.Papers.LCHamSim23
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

set_option warningAsError true in
example : QueryCount (hadamardCircuit (D := Fin 2)) = 1 ∧
    GateCount (hadamardCircuit (D := Fin 2)) = 2 :=
  hadamardCircuit_counts

set_option warningAsError true in
example (U : Matrix (Fin 2) (Fin 2) ℂ) (ψ : QState (Fin 2)) :
    flagWeight U ψ false - flagWeight U ψ true = (Inner ψ (ApplyGate U ψ)).re :=
  flagWeight_sub_eq U ψ
