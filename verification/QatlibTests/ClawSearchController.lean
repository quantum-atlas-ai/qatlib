/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ClawFinding07.MainResults.ClawSearchController

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.ClawSearchController

open Qatlib.Papers.ClawFinding07.MainResults.ClawSearchController

def tree : SearchTree Nat Nat :=
  .branch ⟨[0, 1], [1]⟩ 4
    (fun i : Fin 2 => .leaf ⟨[i.val], [1]⟩)

def detect (r : Rectangle Nat Nat) (_ : Nat) : Bool := r.left.contains 1

example : run id id detect (fun _ => 1) tree = (some (1, 1), 9) := by decide

example : (run id id (fun _ _ => false) (fun _ => 1) tree).1 = none := by decide

end QatlibTests.ClawSearchController
