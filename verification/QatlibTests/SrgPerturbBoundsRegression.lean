/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SrgSearch.PerturbBounds

set_option warningAsError true

open Qatlib.Concepts.SrgSearch

example (k a : ℝ) (hk : 0 < k) (ha : 1 < a) :
    (caseTwoLeading k a (criticalCoupling k a)).mulVec (caseTwoDirection k a) 2 =
      (-criticalCoupling k a * k) * caseTwoDirection k a 2 :=
  congrFun (case_two_leading_direction hk ha) 2

example (x : ℝ) (hx : 0 < x) : 1 - normalizedMarked x ≤ 1 / (2 * x ^ 2) :=
  (normalized_marked_deficit hx).2
