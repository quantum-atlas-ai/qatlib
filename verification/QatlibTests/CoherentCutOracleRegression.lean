/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.GraphQuery.CoherentCutOracle
import Mathlib.Algebra.Group.Fin.Basic

namespace QatlibTests.CoherentCutOracleRegression

open Qatlib.Concepts.GraphQuery.CoherentCutOracle

private def weight (u v : Fin 3) : Nat :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 2
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 5
  else 0

private def path : WeightedGraph (Fin 3) :=
  ⟨weight, by decide, by decide⟩

example : cutValue path {0} = 2 ∧ cutValue path {1} = 7 ∧ cutValue path {0, 1} = 5 := by
  decide

example : cutValue path {0} + cutValue path {1} - cutValue path {0, 1} = 4 := by
  decide

example : rectangleDecode ((adjacencyRequests 0 1).map (cutValue path)) = 2 := by decide
example : rectangleDecode ((adjacencyRequests 0 2).map (cutValue path)) = 0 := by decide
example : (adjacencyRequests (0 : Fin 3) 0).length = 0 := by decide

example : edgeOr path {0, 1} {2} = true ∧ edgeOr path {0} {2} = false := by decide
example : (cutAdjacencyRequests ({1} : Finset (Fin 3))).card = 2 := by decide

example :
    cutPermutation (fun n => Fin.ofNat 11 n) path (({1} : Finset (Fin 3)), 8) = ({1}, 4) := by
  decide

example :
    (cutPermutation (fun n => Fin.ofNat 11 n) path).symm (({1} : Finset (Fin 3)), 4) = ({1}, 8) := by
  decide

example :
    coherentRectangle (Fin.ofNat 11) Fin.val (Fin.ofNat 11) path
        ((({0}, {1}), 8), (0, 0, 0)) =
      ((({0}, {1}), 10), (0, 0, 0)) := by
  decide

example :
    coherentRectangle (Fin.ofNat 11) Fin.val (fun w => if 0 < w then (1 : Fin 2) else 0) path
        ((({0, 1}, {2}), 1), (0, 0, 0)) =
      ((({0, 1}, {2}), 0), (0, 0, 0)) := by
  decide

example : coherentRectangleQueryCount (Fin 2) (Fin.ofNat 11) path = 6 := by decide

end QatlibTests.CoherentCutOracleRegression
