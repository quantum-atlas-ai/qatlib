/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdversarySrch07.AdversarySdp.SourceConsequences

/-! # Small cyclic adversary values on the original input labels -/

open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence
open Qatlib.Papers.AdversarySrch07.AdversarySdp

-- The singleton ordinary list has two cyclic orientations.
example : ospAdvNonneg 1 = 1 := by
  simpa [xi_zero] using osp_adv_nonnegative_odd 0

-- At size two, the four-input optimization has value two.
example : ospAdvNonneg 2 = 2 := by
  simpa [xi_zero] using osp_adv_nonnegative_even 1 (by decide)

-- The sharp signed gain also holds on this first size above the singleton.
example : (ospAdvNeg 2).toReal - (ospAdvNonneg 2).toReal ≤
    1 + 2 / Real.pi * Real.log 2 + 9 / 2 :=
  osp_signed_gain_le_log_two (n := 2) (by decide)
