/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Subdivision

@[expose] public section

/-!
# Strict determinant bound with both sign parameters negative

Each split covers a closed projective interval. Each leaf is certified by
kernel reduction of the integer coefficient test.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

/-- A complete projective chart with both sign parameters negative. -/
theorem both_negative : Positive (-1) (-1) entire := by
  apply splitY
  · apply splitZ
    · apply splitX
      · apply splitY
        · exact leaf 133 (by decide +kernel)
        · apply splitZ
          · exact leaf 138 (by decide +kernel)
          · exact leaf 137 (by decide +kernel)
      · apply splitY
        · exact leaf 142 (by decide +kernel)
        · apply splitZ
          · exact leaf 147 (by decide +kernel)
          · exact leaf 146 (by decide +kernel)
    · exact leaf 92 (by decide +kernel)
  · apply splitZ
    · apply splitX
      · apply splitY
        · apply splitZ
          · exact leaf 138 (by decide +kernel)
          · exact leaf 137 (by decide +kernel)
        · apply splitZ
          · exact leaf 139 (by decide +kernel)
          · exact leaf 138 (by decide +kernel)
      · apply splitY
        · apply splitZ
          · exact leaf 147 (by decide +kernel)
          · exact leaf 145 (by decide +kernel)
        · exact leaf 142 (by decide +kernel)
    · exact leaf 91 (by decide +kernel)

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
