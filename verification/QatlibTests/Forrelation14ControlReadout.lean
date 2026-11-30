/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.Forrelation14.MainResults.ControlReadout

/-! Strict consumer for one-bit sign functions with different phases. -/

set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.Forrelation14.MainResults.Model
open Qatlib.Papers.Forrelation14.MainResults

namespace QatlibTests.Forrelation14ControlReadout

example :
    (∑ x : Cube 1, ((walshBranch (fun y => y 0) x +
        signedUniformBranch (fun y => !(y 0)) x) / 2) ^ 2) =
      (1 + forrelation (fun y : Cube 1 => y 0) (fun y => !(y 0))) / 2 :=
  two_function_plus_probability (fun y => y 0) (fun y => !(y 0))

end QatlibTests.Forrelation14ControlReadout
