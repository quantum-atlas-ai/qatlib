/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MinSearch08.Threshold.Measurements

open Qatlib.Papers.MinSearch08

example :
    (Finset.univ.filter fun i : Fin 3 => (i : ℕ) ≤ 1) =
      (Finset.univ.filter fun i : Fin 3 => (i : ℕ) < 1) ∪
        (Finset.univ.filter fun i : Fin 3 => (i : ℕ) = 1) :=
  weak_marks_eq_strict_union_ties (fun i : Fin 3 => (i : ℕ)) 1

example : (13 / 12 - 1 : ℚ) *
    (∑ i ∈ Finset.range 3, (13 / 12 : ℚ) ^ (i + 1) / 2) =
    (13 / 12 : ℚ) * ((13 / 12 : ℚ) ^ 3 - 1) / 2 :=
  geometric_schedule_identity _ _
