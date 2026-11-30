/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TensorE2E25.DetectRecover

set_option warningAsError true

namespace QatlibTests.TensorEndToEndRegression

open Qatlib.Papers.TensorE2E25.DetectRecover

/-- A consumer can account for input acquisition and loading even with no quantum calls. -/
theorem explicit_input_work :
    (Work.mk 7 2 3 0 0 0 0 0 0 0 0).total = 35 := rfl

end QatlibTests.TensorEndToEndRegression
