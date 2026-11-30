/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.InvFFTSU2Ni25.MainResults.LayerCoefficientBounds
import Mathlib.Tactic.NormNum

/-! Strict consumer for a first layer with a nonreal reflection coefficient. -/

set_option warningAsError true
open scoped BigOperators
open Polynomial
open Qatlib.Papers.InvFFTSU2Ni25.MainResults
open Qatlib.Concepts.NativeNumerics.NlfftPipeline
open Qatlib.Papers.InvFFTSU2Ni25.MainResults

namespace QatlibTests.Papers.InvFFTSU2Ni25.LayerCoefficientBounds

example : a0k (C 1) (C Complex.I) 1 = (Real.sqrt 2 : ℂ) := by
  rw [strip_constant_coefficient_product (C 1) (C Complex.I) (by simp) 1]
  norm_num [stripScale, stripGamma, stripPair, layerStripStepSU2_apply]

example :
    coefficientMass 1 (layerStripStepSU2 (C 1) (C Complex.I)).2.1
      (layerStripStepSU2 (C 1) (C Complex.I)).2.2 = 2 := by
  rw [layer_step_preserves_coefficient_mass 1 (C 1) (C Complex.I) (by simp)
    (by simp only [coeff_C, Nat.one_ne_zero, ite_false]) (by simp)]
  norm_num [coefficientMass]

end QatlibTests.Papers.InvFFTSU2Ni25.LayerCoefficientBounds
