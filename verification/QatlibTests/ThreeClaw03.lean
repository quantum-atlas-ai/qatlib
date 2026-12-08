/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ThreeClaw03.Intermediate.MarkedRegister

open Qatlib.Papers.ThreeClaw03

example : (markedRight ({0, 1, 2} : Finset ℕ) id (fun x => x + 1) {0, 2}).card =
    (selectedClaws ({0, 1, 2} : Finset ℕ) id {0, 2}).card :=
  card_marked_right _ _ _ (fun _ _ h => Nat.add_right_cancel h) _
