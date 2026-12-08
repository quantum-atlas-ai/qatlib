/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdversarySrch07.MainResults.LandauConstant
import Qatlib.Papers.AdversarySrch07.MainResults.SourceAsymptotics

/-! # The ordered-search source supremum and the logarithmic finite-size bound -/

open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.LandauConstant
open Qatlib.Papers.AdversarySrch07.MainResults.LandauTail

-- The normalized elliptic constant before translating from m to the list size 2m.
example : finitePart = Real.log 16 := finite_part_eq_log_sixteen

-- A positive odd size uses the same Euler constant and log 8 as the even sizes.
example : |(ospAdvNonneg 3).toReal - (2 / Real.pi) *
    (Real.log 3 + Real.eulerMascheroniConstant + Real.log 8)| ≤ (9 / Real.pi) * (3 : ℝ)⁻¹ :=
  osp_adv_log_error (n := 3) (by decide)
