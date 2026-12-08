/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ShadowBoot25.Resampling

/-! # Ordinary consumer of conditional shadow bootstrap moments -/

@[expose] public noncomputable section
namespace QatlibTests.ShadowBoot25

open Qatlib.Papers.ShadowBoot25.Resampling

set_option autoImplicit false

/-- Consume the exact conditional law of the observed-record bootstrap mean. -/
theorem consume_bootstrap_mean : BootstrapMeanLaw :=
  bootstrap_mean_law

end QatlibTests.ShadowBoot25
