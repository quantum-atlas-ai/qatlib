/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HiddenShift02.MainResults.PeriodQueryReadout

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.HiddenShift02.MainResults

/-! A strict consumer checks that both allowed frequencies recover the period of a
modulus-six instance and that the decoder distinguishes an out-of-support frequency. -/

example : decodeCharacterPeriod 6 2 = 3 :=
  decode_character_period_of_coprime_frequency (stride := 2) (period := 3) (y := 1)
    (by decide) (by decide)

example : decodeCharacterPeriod 6 4 = 3 :=
  decode_character_period_of_coprime_frequency (stride := 2) (period := 3) (y := 2)
    (by decide) (by decide)

example : decodeCharacterPeriod 6 3 = 2 := by decide

#check actual_value_oracle_preparation
#check known_modulus_character_readout
#check two_stage_character_query_budget
