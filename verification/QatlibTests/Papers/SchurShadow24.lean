/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SchurShadow24.DickeVariance

@[expose] public section

/-!
# Two-copy Schur shadow variance consumer

The test imports the source-specific variance law and checks the complete
Dicke-input Pauli-Y discrepancy.
-/

set_option autoImplicit false

namespace QatlibTests.Papers.SchurShadow24

open Qatlib.Papers.SchurShadow24.DickeVariance

/-- Consume the full variance discrepancy for Appendix D's two-copy input. -/
theorem consumes_dicke_pauli : DickePauliLaw := pauli_y_discrepancy

end QatlibTests.Papers.SchurShadow24
