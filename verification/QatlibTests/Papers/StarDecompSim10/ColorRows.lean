/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.StarDecompSim10.ForestColors.WidthSupport
public import Qatlib.Papers.StarDecompSim10.MainResults.MaskSum

@[expose] public section


/-! # Nonempty rooted-forest regression for actual six-coloring -/

set_option autoImplicit false
noncomputable section
namespace QatlibTests.Papers.StarDecompSim10.ColorRows
open Qatlib.Papers.StarDecompSim10.ForestColors
open Qatlib.Papers.StarDecompSim10.ForestColors.WidthSupport

/-- A genuine one-edge rooted forest has one root and one child. -/
def parent2 (v : Fin 2) : Option (Fin 2) := if v=1 then some 0 else none

/-- The actual nonempty parent relation satisfies the strict-label forest contract. -/
theorem forest2 : ∀ v w, parent2 v=some w → w<v := by
  intro v w h
  simp only [parent2] at h
  split_ifs at h with hv
  · have hw := Option.some.inj h
    subst hw
    subst hv
    decide

/-- The actual two endpoints receive different colors after the prescribed rounds. -/
theorem different2 : colorAt parent2 (logStar 2+1) 1 ≠ colorAt parent2 (logStar 2+1) 0 :=
  colorProper forest2 (logStar 2+1) 1 0 (by simp [parent2])

/-- Every actual color lies in the six-element range on the nonempty example. -/
theorem range2 (v : Fin 2) : colorAt parent2 (logStar 2+1) v < 6 :=
  sixColors parent2 v

end QatlibTests.Papers.StarDecompSim10.ColorRows
