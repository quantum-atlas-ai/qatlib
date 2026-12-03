/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.GenHidShift05.FourierLimits.InvertibleReadout

/-! Concrete consumers of the single-copy Fourier readout in the fixed preprint. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace QatlibTests.HiddenSingleFourier

open Qatlib.Papers.GenHidShift05.FourierLimits.SingleCopyFourier
  (output relationEmbedding measure_relation decodeUnit decode_unit_relation)
open Qatlib.Foundations.PureStateMath (MeasureProb)

/-- A width-two fibre in a three-element group has exact relation probability two thirds. -/
theorem rectangular_readout :
    MeasureProb (output (by decide : 2 ≤ 3) (1 : ZMod 3) 0)
      (Finset.univ.map (relationEmbedding (1 : ZMod 3))) = (2 : ℝ) / 3 :=
  measure_relation (by decide : 2 ≤ 3) (1 : ZMod 3) 0

/-- The unit-frequency decoder uses multiplication by the actual inverse, also at modulus six. -/
theorem composite_readout :
    decodeUnit (4 : ZMod 6) (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 6)) = 4 := by
  let z := ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 6)
  have hy : -((4 : ZMod 6) * z.val) = 4 := by
    change -((4 : ZMod 6) * (5 : ZMod 6)) = 4
    decide
  exact (congrArg (fun y => decodeUnit y z) hy.symm).trans (decode_unit_relation 4 z)

end QatlibTests.HiddenSingleFourier
