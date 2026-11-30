/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdiabaticQLS21.MainResults.DiscreteSummationByParts
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Star.Basic

set_option warningAsError true

open Qatlib.Papers.AdiabaticQLS21

example : (0 : ℤ) = (9 - 1) - (3 + 5) := by
  let K : ℕ → unitary ℤ := fun _ => 1
  let f : ℕ → ℤ := fun n => n
  have h := discrete_adiabatic_summation_by_parts (fun _ => 1) K
    (fun _ => (0 : ℤ)) f f 1 1 (by intro n; simp) 2
  convert h using 1 <;> norm_num [K, f, idealWalk, summationDefect, Finset.sum_range_succ]
