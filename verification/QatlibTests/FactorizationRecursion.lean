/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShorFactoring97.FactorAlgorithm.FactorizationRecursion

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ShorFactoring97.FactorAlgorithm

/-! A strict consumer checks multiplicities and rejection of a nondivisor. -/

example : (factorWithSplitter (fun _ => some 2) 12).factors = some [2, 2, 3] := by
  decide

example : (factorWithSplitter (fun _ => some 2) 12).splitterCalls = 2 := by
  decide

example : (factorWithSplitter (fun _ => some 5) 12).factors = none := by
  decide

#check factorization_splitter_guarantee
