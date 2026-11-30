/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.GraphGeometry.GeometricQueryOutput
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace QatlibTests.GeometricQueryOutput

open Qatlib.Concepts.GraphGeometry.GeometricQueryOutput

example : checkQueries id [true, false, true] = (false, 2) := by decide

private def linePoints : Fin 3 → ℝ := ![0, 1, 3]

private noncomputable def lineDistance : DistanceOracle linePoints where
  distance i j := dist (linePoints i) (linePoints j)
  accurate _ _ := rfl

example : (verifyFarthest lineDistance 0 1 2).1 = true := by
  apply (verifyFarthest_accepts lineDistance 0 1 2).2
  intro i
  fin_cases i <;> norm_num [linePoints, Real.dist_eq]

example : (verifyFarthest lineDistance 0 1 2).2 ≤ 4 :=
  verifyFarthest_count_le lineDistance 0 1 2

private def collinearPoints : Fin 3 → ℝ × ℝ := ![(0, 0), (2, 0), (1, 0)]

private noncomputable def collinearOracle : PlaneOracle collinearPoints where
  same i j := decide (collinearPoints i = collinearPoints j)
  area i j k := turn (collinearPoints i) (collinearPoints j) (collinearPoints k)
  along i j k := projection (collinearPoints i) (collinearPoints j) (collinearPoints k)
  same_spec _ _ := decide_eq_true_iff
  area_spec _ _ _ := rfl
  along_spec _ _ _ := rfl

private def certificate : HullCertificate 3 where
  chosen := {0, 1}
  cover _ := .segment ⟨0, by decide⟩ ⟨1, by decide⟩

private theorem collinear_accepts : (verifyHull collinearOracle certificate).1 = true := by
  rw [verifyHull, checkQueries_accepts]
  intro q queried
  unfold HullCertificate.queries at queried
  obtain ⟨i, _, requested⟩ := List.mem_flatMap.mp queried
  change q ∈ [PlaneQuery.distinct 0 1, PlaneQuery.zeroTurn 0 1 i,
    PlaneQuery.inward 0 1 i, PlaneQuery.inward 1 0 i] at requested
  rw [collinearOracle.answer_true_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at requested
  rcases requested with rfl | rfl | rfl | rfl
  · norm_num [PlaneQuery.Holds, collinearPoints]
  · fin_cases i <;> norm_num [PlaneQuery.Holds, collinearPoints, turn]
  · fin_cases i <;> norm_num [PlaneQuery.Holds, collinearPoints, projection]
  · fin_cases i <;> norm_num [PlaneQuery.Holds, collinearPoints, projection]

example : (verifyHull collinearOracle certificate).2 ≤ 12 :=
  verifyHull_count_le collinearOracle certificate

example :
    convexHull ℝ (collinearPoints '' (↑certificate.chosen : Set (Fin 3))) =
      convexHull ℝ (Set.range collinearPoints) :=
  verifyHull_sound collinearOracle certificate collinear_accepts

example {S : Set (ℝ × ℝ)} (convex : Convex ℝ S)
    (first : (0, 0) ∈ S) (second : (2, 0) ∈ S) (third : (0, 2) ∈ S) :
    (1 / 2, 1 / 2) ∈ S :=
  mem_convex_of_triangle convex first second third
    (by norm_num [turn]) (by norm_num [turn]) (by norm_num [turn]) (by norm_num [turn])

end QatlibTests.GeometricQueryOutput
