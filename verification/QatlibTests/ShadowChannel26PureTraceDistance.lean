/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShadowChannel26.MainResults.PureTraceDistance

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Papers.ShadowChannel26.MainResults

namespace QatlibTests.ShadowChannel26PureTraceDistance

local notation "basisKet" => Qatlib.Foundations.PureStateMath.Ket

/-- A rank-one effect saturates the trace distance of distinct one-qubit basis states. -/
theorem basis_state_trace_distance :
    let Δ := outerProduct (basisKet (0 : Fin 2)) - outerProduct (basisKet (1 : Fin 2))
    ∃ (e : QState (Fin 2)) (value : ℝ), Normalized e ∧ 0 < value ∧
      Δ *ᵥ e = (value : ℂ) • e ∧ Δ.traceNorm = 2 * ((outerProduct e * Δ).trace).re := by
  apply pure_trace_distance_attained _ _ (normalized_ket _) (normalized_ket _)
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : basisKet (1 : Fin 2) 0 = 0 := Qatlib.Foundations.PureStateMath.ket_ne h01
  simp [outerProduct_apply, h10] at h00

end QatlibTests.ShadowChannel26PureTraceDistance
