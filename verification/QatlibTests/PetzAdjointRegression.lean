/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpinChainMix26.RapidMixing.PetzAdjoint

open Matrix
open Qatlib.Papers.SpinChainMix26.RapidMixing.RapidMixingPetzCoreDefs
open Qatlib.Papers.SpinChainMix26.RapidMixing (petzHeisenberg petz_heisenberg_trace_dual)

set_option autoImplicit false
set_option warningAsError true

private noncomputable def wholeSite : PetzCut 1 1 :=
  ⟨Fintype.equivOfCardEq (by simp)⟩

/-- The whole-site qubit update pairs an actual basis density and a Pauli observable. -/
theorem whole_site_petz_trace_pairing :
    (petzHeatBath (d := 2) wholeSite 1 (Matrix.diagonal ![1, 0]) *
      Matrix.diagonal ![1, -1]).trace =
    (Matrix.diagonal ![1, 0] *
      petzHeisenberg (d := 2) wholeSite 1 (Matrix.diagonal ![1, -1])).trace := by
  exact petz_heisenberg_trace_dual (d := 2) wholeSite 1 _ _
