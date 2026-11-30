/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShadowHam24.MainResults.PauliShadowRotation

/-! Strict ordinary-module consumer for the Pauli shadow circuit and pair readout. -/

open Qatlib.Papers.ShadowHam24
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.ShadowHam24.MainResults.CopyBoundary

set_option warningAsError true in
example : ((pauliShadowWord 3).filter fun g => g.isRight).length = 3 :=
  (pauliShadowWord_cost 3).2.2.1

set_option warningAsError true in
example (ψ : Fin (2 ^ 3) → ℂ) (hψ : stateNormalised ψ)
    (h : 2 / 3 ≤ ‖conjugateOverlap ψ‖) : 13 / 24 ≤ pairDecisionWeight ψ :=
  (conjugatePair_success ψ hψ).2 h
