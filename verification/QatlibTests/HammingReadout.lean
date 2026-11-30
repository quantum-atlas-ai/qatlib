/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QMachineLearn14.MainResults.HammingReadout
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.HammingReadout

open Qatlib.Papers.QMachineLearn14.MainResults.HammingReadout

private def zeroBits : Fin 1 → Bool := fun _ => false
private def oneBits : Fin 1 → Bool := fun _ => true

example : equalityMask zeroBits oneBits 0 = false := by
  decide

example : Complex.normSq (readout (distanceAngle zeroBits zeroBits) false) = 1 := by
  simp [readout_zero, distanceAngle]

example (θ : ℝ) : Complex.I * readout θ true = (Real.sin θ : ℂ) :=
  rephased_readout_one θ

end QatlibTests.HammingReadout
