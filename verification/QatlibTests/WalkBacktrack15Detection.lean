/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.WalkBacktrack15.TreeDetection.MarkedPath
import Qatlib.Papers.WalkBacktrack15.TreeDetection.ThresholdRepeat

open Qatlib.Papers.WalkBacktrack15.TreeDetection
open MeasureTheory ProbabilityTheory

namespace QatlibTests.WalkBacktrack15Detection

private def children (v : Fin 4) : Finset (Fin 4) :=
  if v = 0 then {1, 3} else if v = 1 then {2} else ∅

private def marked (v : Fin 4) : Bool := decide (v = 2)

private def depth (v : Fin 4) : ℕ := if v = 3 then 1 else v.val

private def path : Finset (Fin 4) := {1, 2}

example :
    diffuseLayer 0 2 children marked {1, 3}
        (diffuseLayer 0 2 children marked {0, 2} (markedPathAmplitude 0 2 path depth)) =
      markedPathAmplitude 0 2 path depth := by
  have fixed (layer : Finset (Fin 4)) :
      diffuseLayer 0 2 children marked layer (markedPathAmplitude 0 2 path depth) =
        markedPathAmplitude 0 2 path depth :=
    diffuseLayer_marked_path 0 2 children marked path depth rfl (by decide)
      (by decide) (by decide) layer
  rw [fixed, fixed]

example : (1 / 2 : ℝ) ≤ markedPathAmplitude 0 2 path depth 0 ^ 2 /
    ∑ v, markedPathAmplitude 0 2 path depth v ^ 2 :=
  marked_path_root_overlap 0 2 path depth (by decide) (by decide) (by decide)

example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Fin 32 → Ω → ℝ) (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hr : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ i, (1 / 2 : ℝ) ≤ ∫ x, X i x ∂μ) :
    μ.real {ω | (∑ i, X i ω) < 12} ≤ Real.exp (-1) := by
  have h := false_negative_le X hi hm hr hp
  norm_num at h
  exact h

end QatlibTests.WalkBacktrack15Detection
