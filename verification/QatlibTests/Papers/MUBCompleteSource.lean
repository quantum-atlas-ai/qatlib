/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.MUBShadowWC23.CompleteSpan

@[expose] public section

namespace QatlibTests.Papers.MUBCompleteSource
open Qatlib.Papers.MUBShadowWC23.UniformChannel

/-- An ordinary import exposes the full uniform reconstruction law for any input matrix. -/
theorem consumes_complete_uniform : CompleteUniformLaw :=
  complete_uniform_law

end QatlibTests.Papers.MUBCompleteSource
