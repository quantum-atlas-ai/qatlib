/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GraphCut20.CutQuery

set_option warningAsError true

open Qatlib.Papers.GraphCut20
open scoped BigOperators

example (w : Fin 4 → Fin 4 → ℕ) (hsym : ∀ u v, w u v = w v u)
    (S T : Finset (Fin 4)) (h : Disjoint S T) :
    threeCuts (cutWeight w) S T = crossWeight w S T :=
  three_cuts_eq_cross_weight w hsym S T h

example (r ell C D : ℕ) (cost : Fin r → ℕ) (hr : r ≤ ell)
    (hcost : ∀ i, cost i ≤ C * ell ^ 5 + D * (1024 * ell ^ 2) * ell ^ 3) :
    (∑ i, cost i) ≤ (C + 1024 * D) * ell ^ 6 :=
  component_query_budget r ell C D cost hr hcost

example (r ell C D : ℕ) (cost : Fin r → ℕ) (hr : r ≤ ell)
    (hcost : ∀ i, cost i ≤ C * (1024 * ell ^ 2) * ell ^ 5 +
      D * (1024 * ell ^ 2) ^ 2 * ell ^ 3) :
    (∑ i, cost i) ≤ (1024 * C + 1024 ^ 2 * D) * ell ^ 8 :=
  forest_query_budget r ell C D cost hr hcost

example : answerBits 4 3 = 6 := by decide
