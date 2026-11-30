/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LiftAdversary20.MainResults.CompletionCover

set_option warningAsError true
set_option autoImplicit false

open Qatlib.Papers.LiftAdversary20.MainResults

private def matchingBits : PartialBoolFun 2 where
  domain := {x | x 0 = x 1}
  value := fun x => x 0

example : classicalAdversaryValue matchingBits ≤ completionCoverValue matchingBits ∧
    completionCoverValue matchingBits ≤ 2 * classicalAdversaryValue matchingBits :=
  ⟨cAdv_le_completionCoverValue _, completionCoverValue_le_two_cAdv _⟩

example {g : (Fin 2 → Bool) → Bool} {q : (Fin 2 → Bool) → Fin 2 → ℝ}
    (h : CompletionCover matchingBits g q) :
    g (fun _ => false) = false ∧ g (fun _ => true) = true :=
  ⟨h.1 _ rfl, h.1 _ rfl⟩
