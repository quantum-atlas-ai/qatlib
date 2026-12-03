/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.FourierLimits.RectangularReadout

/-! A concrete consumer of the alternate single-copy Fourier readout bound. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.HiddenRectangularReadout

open Qatlib.Papers.GenHidShift05.ShiftPgm.OraclePreparation (Address)
open Qatlib.Papers.GenHidShift05.FourierLimits.RectangularReadout
  (readoutSuccess exists_readout_le)

/-- Any decoder of the two frequencies in the width-two, modulus-five example has
some shift whose success probability is at most two fifths. -/
theorem width_two_worst_case (decode : Address 2 5 → ZMod 5) :
    ∃ s : ZMod 5, readoutSuccess 0 s decode ≤ (2 : ℝ) / 5 :=
  exists_readout_le 0 decode

end QatlibTests.HiddenRectangularReadout
