/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Data.ZMod.Basic
import Qatlib.Papers.SemigroupDLP13.MainResults.OracleRecovery

/-!
# Oracle recovery on a transient power

In the multiplicative monoid of integers modulo four, the powers of two enter the
one-element cycle at exponent two. The target two lies before that cycle.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.SemigroupOracleRecovery

open Qatlib.Papers.SemigroupDLP13.MainResults

/-- The instantiated reduction recovers the transient exponent after two membership tests.
The periodic group has one element, so the oracle returns its positive exponent one. -/
theorem recover_transient_exponent :
    recoverExponent (2 : ZMod 4) 2 2 1 3 (fun _ => 1) = (1, 2) := by
  decide +kernel

end QatlibTests.SemigroupOracleRecovery
