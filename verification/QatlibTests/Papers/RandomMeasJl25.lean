/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.RandomMeasJl25.TraceTerms

/-! # Consumer of the trace-term enumeration law -/

@[expose] public section
namespace QatlibTests.RandomMeasJl25

open Qatlib.Papers.RandomMeasJl25.TraceTerms

set_option autoImplicit false
set_option warningAsError true

/-- Consume the general count and averaging result through its ordinary import. -/
theorem use_enumeration : TraceEnumerationLaw := trace_enumeration

end QatlibTests.RandomMeasJl25
end
