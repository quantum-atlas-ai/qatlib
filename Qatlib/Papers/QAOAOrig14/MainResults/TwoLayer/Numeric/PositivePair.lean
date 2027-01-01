/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric.Subdivision

@[expose] public section

/-!
# Strict determinant bound with both sign parameters positive

Each split covers a closed projective interval. Each leaf is certified by
kernel reduction of the integer coefficient test.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric

/-- A complete projective chart with both sign parameters positive. -/
theorem both_positive : Positive 1 1 entire := by
  apply splitY
  · apply splitZ
    · exact leaf 92 (by decide +kernel)
    · exact leaf 92 (by decide +kernel)
  · apply splitZ
    · apply splitX
      · apply splitY
        · exact leaf 131 (by decide +kernel)
        · exact leaf 133 (by decide +kernel)
      · exact leaf 132 (by decide +kernel)
    · apply splitX
      · apply splitY
        · apply splitZ
          · apply splitX
            · apply splitY
              · apply splitZ
                · exact leaf 184 (by decide +kernel)
                · exact leaf 184 (by decide +kernel)
              · apply splitZ
                · apply splitX
                  · exact leaf 220 (by decide +kernel)
                  · apply splitY
                    · apply splitZ
                      · apply splitX
                        · exact leaf 271 (by decide +kernel)
                        · apply splitY
                          · apply splitZ
                            · exact leaf 286 (by decide +kernel)
                            · exact leaf 286 (by decide +kernel)
                          · apply splitZ
                            · exact leaf 286 (by decide +kernel)
                            · apply splitX
                              · exact leaf 322 (by decide +kernel)
                              · apply splitY
                                · apply splitZ
                                  · exact leaf 336 (by decide +kernel)
                                  · exact leaf 336 (by decide +kernel)
                                · apply splitZ
                                  · exact leaf 336 (by decide +kernel)
                                  · exact leaf 336 (by decide +kernel)
                      · exact leaf 235 (by decide +kernel)
                    · apply splitZ
                      · exact leaf 236 (by decide +kernel)
                      · exact leaf 236 (by decide +kernel)
                · exact leaf 185 (by decide +kernel)
            · apply splitY
              · apply splitZ
                · exact leaf 188 (by decide +kernel)
                · exact leaf 188 (by decide +kernel)
              · apply splitZ
                · apply splitX
                  · apply splitY
                    · apply splitZ
                      · apply splitX
                        · apply splitY
                          · apply splitZ
                            · exact leaf 287 (by decide +kernel)
                            · exact leaf 287 (by decide +kernel)
                          · apply splitZ
                            · exact leaf 287 (by decide +kernel)
                            · apply splitX
                              · apply splitY
                                · apply splitZ
                                  · exact leaf 336 (by decide +kernel)
                                  · exact leaf 336 (by decide +kernel)
                                · apply splitZ
                                  · exact leaf 336 (by decide +kernel)
                                  · exact leaf 336 (by decide +kernel)
                              · exact leaf 323 (by decide +kernel)
                        · exact leaf 274 (by decide +kernel)
                      · exact leaf 237 (by decide +kernel)
                    · apply splitZ
                      · exact leaf 237 (by decide +kernel)
                      · exact leaf 237 (by decide +kernel)
                  · exact leaf 225 (by decide +kernel)
                · exact leaf 188 (by decide +kernel)
          · exact leaf 137 (by decide +kernel)
        · apply splitZ
          · apply splitX
            · apply splitY
              · apply splitZ
                · exact leaf 186 (by decide +kernel)
                · exact leaf 186 (by decide +kernel)
              · exact leaf 181 (by decide +kernel)
            · apply splitY
              · apply splitZ
                · exact leaf 189 (by decide +kernel)
                · exact leaf 189 (by decide +kernel)
              · exact leaf 184 (by decide +kernel)
          · exact leaf 139 (by decide +kernel)
      · exact leaf 132 (by decide +kernel)

end Qatlib.Papers.QAOAOrig14.MainResults.TwoLayer.Numeric
