/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShorFactoring97.DlogCRTRecovery.VerifiedClockDecoder

set_option warningAsError true

open Qatlib.Papers.ShorFactoring97.DlogCRTRecovery

example : decodeShorClock 7 8 1 (3 : ZMod 7) 2 [(4, 0), (3, 3)] = some 2 := by
  decide +kernel

example : decodeShorClock 7 8 1 (3 : ZMod 7) 2 [(4, 0)] = none := by
  decide +kernel

example : decodeShorClock 7 8 3 (3 : ZMod 7) 2 [(4, 0)] = some 2 := by
  decide +kernel
