/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SubgraphDet26.MainResults.CertificateSecondMoment
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Finset
open scoped BigOperators
open Qatlib.Papers.SubgraphDet26.MainResults

private def count (x : Bool) : ℝ := if x then 2 else 0

example : (1 / 2 : ℝ) ≤ ∑ _ ∈ univ.filter (fun x => 0 < count x), (1 / 2 : ℝ) := by
  convert certificate_presence_mass_ge (fun _ : Bool => 1 / 2) count
    (by intro x; norm_num)
    (by intro x; cases x <;> norm_num [count])
    (by norm_num [Fintype.sum_bool, count]) (W := 0) (by norm_num)
    (by norm_num [Fintype.sum_bool, count]) using 1
  norm_num
