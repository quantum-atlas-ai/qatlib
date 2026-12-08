/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ICPOVMOpt24.Dilation

/-! # Ordinary consumer of the four-outcome qubit dilation contract -/

@[expose] public noncomputable section
namespace QatlibTests.ICPOVMOpt24

open Qatlib.Papers.ICPOVMOpt24.Dilation

set_option autoImplicit false

/-- Use the occupied-column and Born-trace contract for the two-qubit dilation. -/
theorem consume_two_qubit_readout : TwoQubitReadout :=
  two_qubit_readout

end QatlibTests.ICPOVMOpt24
