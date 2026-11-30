/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SemiDirectHSP04.MainResults.SubgroupClassification

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.SemiDirectHSP04.MainResults.Model
open Qatlib.Papers.SemiDirectHSP04.MainResults

example (hp : Nat.Prime 3) (K : Subgroup (Ppr 3 2 (canonicalUnit 3 2 hp (by decide))
    (canonicalUnit_pow_eq_one 3 2 hp (by decide) (by decide)))) :
    ∃ a b, K = Subgroup.zpowers a ⊔ Subgroup.zpowers b := by
  rcases classify_subgroups hp (by decide) (by decide) K with
    ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩
  · exact ⟨_, 1, by simpa using h⟩
  · exact ⟨_, _, h⟩
  · exact ⟨_, 1, by simpa using h⟩
