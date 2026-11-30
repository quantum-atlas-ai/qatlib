/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Clustering13.MedoidCosts

set_option warningAsError true

open Qatlib.Papers.Clustering13
open scoped BigOperators

example {I D : Type} [AddGroup D] (d : I → I → D) (i j : I) (a : D) :
    (distanceQuery d).symm (distanceQuery d (i, j, a)) = (i, j, a) :=
  (distanceQuery d).symm_apply_apply _

example {I D : Type} [AddGroup D] (d : I → I → D) (i j k : I) (a : D) :
    sumQuery d i [j, k] a = a + (d i j + d i k) := by
  simp [sum_query_eq]

example {k : ℕ} (size : Fin k → ℝ) (hk : 0 < k) (h : ∀ i, 0 ≤ size i) :
    Real.sqrt ((∑ i, size i) / k) * (∑ i, size i * Real.sqrt (size i)) ≤ ∑ i, size i ^ 2 :=
  centre_update_gain size hk h
