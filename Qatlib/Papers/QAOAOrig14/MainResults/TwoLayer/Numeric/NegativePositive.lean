/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Subdivision

@[expose] public section

/-!
# Strict determinant bound with negative first sign and positive second sign

Each split covers a closed projective interval. Each leaf is certified by
kernel reduction of the integer coefficient test.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

/-- A complete projective chart with negative first sign and positive second sign. -/
theorem second_positive : Positive (-1) 1 entire := by
  apply splitY
  · apply splitZ
    · exact leaf 92 (by decide +kernel)
    · exact leaf 92 (by decide +kernel)
  · apply splitZ
    · exact leaf 92 (by decide +kernel)
    · exact leaf 91 (by decide +kernel)

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
