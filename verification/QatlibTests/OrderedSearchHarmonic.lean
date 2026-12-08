/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdversarySrch07.AdversarySdp.HarmonicCompare
import Qatlib.Papers.AdversarySrch07.AdversarySdp.HarmonicQuery

/-!
# The harmonic ordered-search witness on small lists

Check a displayed matrix entry at size four, both zero rows at size five,
and the objective supplied to the true adversary supremum.
-/

open scoped Matrix Matrix.Norms.L2Operator
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open Qatlib.Papers.AdversarySrch07.MainResults (ospAdvNonneg ospDelta ospInput)
open Qatlib.Concepts.GramQueryCore.LowerBoundTools (sourceAlphabetDelta)

example : (((cyclicWeights 4 (harmonicWeight 4)).map Complex.ofRealHom) ⊙ ospDelta 4 0) 0 6 =
    (1 / (Real.pi * 2) : ℝ) := by
  norm_num [Matrix.hadamard_apply, Matrix.map_apply, cyclicWeights, harmonicWeight,
    circleDistance, Nat.dist, ospDelta, ospInput, sourceAlphabetDelta]

example (y : Fin 10) :
    let M := ((cyclicWeights 5 (harmonicWeight 5)).map Complex.ofRealHom) ⊙ ospDelta 5 0
    M 2 y = 0 ∧ M 7 y = 0 := by
  constructor
  · exact (harmonic_mask_middle_zero (n := 5) (by decide) 0 0 false y).1
  · exact (harmonic_mask_middle_zero (n := 5) (by decide) 0 0 true y).1

example : ENNReal.ofReal ((2 / Real.pi) * (harmonic 2 : ℝ)) ≤ ospAdvNonneg 5 :=
  harmonic_le_source_adversary (n := 5) (by decide)

example : ‖((cyclicWeights 1 (harmonicWeight 1)).map Complex.ofRealHom) ⊙ ospDelta 1 1‖ ≤ 1 :=
  harmonic_mask_contraction 1 (by decide) 1


example : ENNReal.ofReal ((2 / Real.pi) * (harmonic 0 : ℝ)) < ospAdvNonneg 1 :=
  harmonic_lt_source_adversary (n := 1) (by decide)
