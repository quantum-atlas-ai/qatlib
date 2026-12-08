/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.EvenMansour12.FourierSupport.ShiftCancellation

open Qatlib.Papers.EvenMansour12

example : fibreCoefficient (fun _ : Bool => true) true
    (fun x => if x then 1 else -1) = 0 := by
  let flip : Bool ≃ Bool :=
    ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  exact fibre_coefficient_eq_zero _ _ _ flip (fun _ => rfl)
    (fun x => by cases x <;> decide)
