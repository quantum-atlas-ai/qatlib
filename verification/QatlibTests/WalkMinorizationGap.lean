/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.WalkSearch06.ReverseWalk.MinorizationGap
import Qatlib.Papers.WalkSearch06.ReverseWalk.ConditionalStates

set_option warningAsError true

open Qatlib.Papers.WalkSearch06.ReverseWalk
open Qatlib.Papers.WalkSearch06.ReverseWalk.ConditionalStates
open Qatlib.Papers.WalkSearch06.ReverseWalk.TimeReversal
open Qatlib.Concepts.WalkSearch.MnrsAmplify.search_via_quantum_walk_proposition3
open scoped BigOperators

/-- Half-refreshing the directed three-cycle keeps its directional transitions. -/
noncomputable def refreshedThreeCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  fun x y => (exampleP x y + examplePi y) / 2

/-- The concrete chain still differs from its time reversal. -/
theorem refreshedThreeCycle_not_reversible :
    timeReversal refreshedThreeCycle examplePi ≠ refreshedThreeCycle := by
  intro h
  have he := congrFun (congrFun h 0) 2
  norm_num [timeReversal, refreshedThreeCycle, examplePi, exampleP] at he

/-- The actual three-state discriminant contracts nonstationary vectors by one half. -/
theorem refreshedThreeCycle_nonstationary (w : EuclideanSpace ℂ (Fin 3))
    (hw : inner ℂ (stationaryVector examplePi) w = 0) :
    ‖Matrix.toEuclideanLin (sourceDiscriminant refreshedThreeCycle examplePi) w‖ ≤
      (1 / 2 : ℝ) * ‖w‖ := by
  have hnorm : ∑ x, examplePi x = 1 := by norm_num [Fin.sum_univ_three, examplePi]
  have hrow (x : Fin 3) : ∑ y, refreshedThreeCycle x y = 1 := by
    fin_cases x <;> norm_num [Fin.sum_univ_three, refreshedThreeCycle, examplePi, exampleP]
  have hstat (y : Fin 3) : ∑ x, examplePi x * refreshedThreeCycle x y = examplePi y := by
    fin_cases y <;> norm_num [Fin.sum_univ_three, refreshedThreeCycle, examplePi, exampleP]
  have hminor (x y : Fin 3) : (1 / 2 : ℝ) * examplePi y ≤ refreshedThreeCycle x y := by
    fin_cases x <;> fin_cases y <;> norm_num [refreshedThreeCycle, examplePi, exampleP]
  have h := discriminant_minorization refreshedThreeCycle examplePi (1 / 2) (by norm_num)
    (by norm_num) examplePi_pos hnorm hrow hstat hminor w hw
  convert h using 1
  ring
