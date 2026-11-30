/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.WongMultimark16.Search

set_option warningAsError true

open Qatlib.Papers.WongMultimark16
open scoped Matrix

example (M : ℝ) (hM : 0 < M) :
    firstStageRate M 1 < firstStageRate M 2 :=
  first_stage_rate_bridge_lt_same_clique M hM

example (M : ℝ) (hM : 0 < M) :
    ‖(Qatlib.Foundations.PureStateMath.HamiltonianEvolution
      (transferHamiltonian (Real.sqrt (2 / M)))
      (Real.pi / 2 * Real.sqrt (M / 2)) *ᵥ ![0, 1]) 0‖ ^ 2 = 1 :=
  second_stage_transfer_time M 2 hM (by norm_num)
