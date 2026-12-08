/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.RealShadows25.VisibleSpace

/-! # The finite visible-space law for real classical shadows -/

@[expose] public section
namespace QatlibTests.RealShadows25

open Qatlib.Papers.RealShadows25.VisibleSpace

set_option autoImplicit false
set_option warningAsError true

/-- Consume the general visible-space theorem through the ordinary Dev module. -/
theorem use_visible : VisibleLaw := visible_law

/-- Compare the actual single-qubit dimension with the printed numerator. -/
theorem use_qubit :
    Module.finrank ℂ (symSpace 2) = 3 ∧ (2 * (2 - 1) / 2 : ℕ) = 1 :=
  visible_qubit_witness

end QatlibTests.RealShadows25
end
