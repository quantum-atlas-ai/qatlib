/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OutBoolMult12.TriangleSearch.Projection

open Qatlib.Papers.OutBoolMult12

private def leftBits (_ : Unit) (_ : Bool) : Bool := true

private def rightBits (_ : Bool) (_ : Unit) : Bool := true

example : reportWitness leftBits rightBits ({((), ())} : Finset (Unit × Unit)) ((), ()) true =
    some ∅ := by decide

example : reportWitness leftBits rightBits (∅ : Finset (Unit × Unit)) ((), ()) false =
    none := by decide

example : (remaining leftBits rightBits ({((), ())} : Finset (Unit × Unit))).card = 1 := by
  have h := accepted_report_spends_one leftBits rightBits
    (eligible := {((), ())}) (e := ((), ())) (k := true) (eligible' := ∅) (by decide)
  simpa [remaining] using h.symm

example : (0 : ℕ) = 0 ∧ 0 + 1 ≤ 1 := by
  let zeroLeft : Unit → Bool → Bool := fun _ _ => false
  let mask : Finset (Unit × Unit) := {((), ())}
  have hzero : remaining zeroLeft rightBits mask = ∅ := by
    change remaining (fun _ _ => false) rightBits {((), ())} = ∅
    decide
  exact zero_output_calls_le_blocks zeroLeft rightBits (.empty mask) hzero (le_refl 1)
