/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.CollectiveRM23.SpinVariance

@[expose] public section

/-!
# Collective spin variance consumer

The consumer checks the finite realization of Observation 2 and uses the
same up-state observable in the source-sign check.
-/

set_option autoImplicit false

namespace QatlibTests.Papers.CollectiveRM23

open Qatlib.Papers.CollectiveRM23.SpinVariance

/-- Consume the full finite-design law and the physical up-state example. -/
theorem consumes_spin_variance : SpinVarianceLaw := spin_variance_law

end QatlibTests.Papers.CollectiveRM23
