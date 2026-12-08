/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.DuttCSHORE23.WeightedShots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

@[expose] public section

namespace QatlibTests.Papers.DuttWeightedShots

open Qatlib.Papers.DuttCSHORE23
open scoped BigOperators

/-- The second basis is chosen with probability one eighth. -/
def biasedLaw (b : Fin 2) : ℚ := if b = 1 then 1 / 8 else 7 / 8

/-- Only the second basis hits the observable. -/
def secondBasis (b : Fin 2) : Bool := decide (b = 1)

/-- For the hit setting chosen with probability one eighth, a plus-sign probability of
three fourths gives a weighted estimator with sign mean one half. -/
theorem one_eighth_hit :
    (∑ b : Fin 2, biasedLaw b * weightedShot biasedLaw secondBasis b (signMean (3 / 4))) = 1 / 2 := by
  have hhit : 0 < hitMass biasedLaw secondBasis := by
    norm_num [hitMass, biasedLaw, secondBasis, Fin.sum_univ_two]
  have hmean : signMean (3 / 4) = 1 / 2 := by norm_num [signMean]
  exact weighted_shot_mean biasedLaw secondBasis (fun _ => signMean (3 / 4)) (1 / 2) hhit
    (by intro _ _; exact hmean)

/-- Two certain hits contribute total raw weight two in this estimator. -/
theorem two_raw_weights :
    weightedShot (fun _ : Unit => 1) (fun _ => true) () 1 +
      weightedShot (fun _ : Unit => 1) (fun _ => true) () 1 = 2 :=
  two_certain_hits

end QatlibTests.Papers.DuttWeightedShots
