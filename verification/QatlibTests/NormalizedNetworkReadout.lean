/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TensorNetwork08.MainResults.NormalizedNetworkReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.TensorNetwork08.MainResults

/-! Strict consumers check the empty dilation word, which is the identity. -/

example : GateCount (tensorReadoutWord (I := Fin 1) [] (-Complex.I)) = 2 := by
  rw [tensor_readout_gate_count]
  rfl

example : MeasureProb (tensorReadoutState [] 1 (0 : Fin 1)) (tensorPlusEvent (Fin 1)) = 1 := by
  have h : IsUnitaryCircuit (dilationWord (I := Fin 1) []) := by
    intro U hU
    cases hU
  rw [tensor_readout_plus_probability [] 1 0 h (by simp)]
  norm_num [dilationWord, Ket]

#check tensor_readout_unitary
#check normalized_network_readout_budget
