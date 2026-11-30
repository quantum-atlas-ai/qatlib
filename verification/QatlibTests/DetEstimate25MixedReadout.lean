/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DetEstimate25.MainResults.MixedReadout

/-! Strict ordinary-module consumer for the mixed-state phase readout and its cost. -/

open Qatlib.Papers.DetEstimate25
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Foundations.QueryWordCore.Circuit

set_option warningAsError true in
example (U V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℝ)
    (hV : V * V.conjTranspose = 1)
    (heigen : ∀ j, Qatlib.Foundations.PureStateMath.ApplyGate U (fun i => V i j) =
      Complex.exp (2 * Real.pi * Complex.I * lam j) • (fun i => V i j)) (z : Fin 8) :
    mixedPointerWeight U z = (pointerLaw (by decide) (by decide) lam).prob z :=
  mixedPointerWeight_ptrLaw (by decide) (by decide) U V lam hV heigen z

set_option warningAsError true in
example : (∑ _i : Fin 3, QueryCount (countedPhaseCircuit (I := Fin 2) 8)) = 3 * 7 :=
  (mixedPhaseCircuit_total_cost 2 8 3 (by decide)).1
