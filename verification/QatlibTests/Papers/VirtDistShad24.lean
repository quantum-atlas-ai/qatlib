/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.VirtDistShad24.DistinctShots

/-!
# Consumer of the distinct-shot normalization law
-/

@[expose] public section
namespace QatlibTests.VirtDistShad24

open Qatlib.Papers.VirtDistShad24.DistinctShots

set_option autoImplicit false
set_option warningAsError true

/-- Consume the general trace-normalization theorem from its ordinary import. -/
theorem use_normalization : OrderedNormalization := ordered_normalization

end QatlibTests.VirtDistShad24
end
