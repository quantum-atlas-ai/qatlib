/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.InteractPic18.MainResults.AcceptedSchedule

/-! Strict ordinary-module consumer for the accepting readout trajectory. -/

open Qatlib.Papers.InteractPic18
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open scoped Matrix

set_option warningAsError true in
example (J : Matrix (Fin 2) (Fin 1) ℂ) (ψ : QState (Fin 1))
    (words : List (Matrix (Fin 2) (Fin 2) ℂ)) :
    acceptedRun J ψ words = J *ᵥ ((words.map fun W => compress J W J).prod *ᵥ ψ) :=
  acceptedRun_eq J ψ words
