/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TruncDyson18.MainResults.ActualAmplification

/-! Strict ordinary-module consumer for the literal oblivious amplification word. -/

open Qatlib.Papers.TruncDyson18
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open scoped Matrix Matrix.Norms.L2Operator

set_option warningAsError true in
example (J : Matrix (Fin 2) (Fin 1) ℂ) : adjointQueryCount (amplificationWord J) = 3 :=
  (amplificationWord_counts J).1

set_option warningAsError true in
example (W : Matrix (Fin 2) (Fin 2) ℂ) (J : Matrix (Fin 2) (Fin 1) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hJ : IsIsometry J) :
    evaluate W (amplificationWord J) * J =
      J * (compress J W J + compress J W J) + W * J *
        (1 - (compress J W J + compress J W J)ᴴ * (compress J W J + compress J W J)) :=
  amplified_frame_eq W J hW hJ
