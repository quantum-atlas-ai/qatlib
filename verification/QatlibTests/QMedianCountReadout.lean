/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QMedianStats98.MainResults.CountReadoutReduction
import Mathlib.Tactic.NormNum

open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Papers.QMedianStats98.MainResults.Model
open Qatlib.Papers.QMedianStats98

namespace QatlibTests.QMedianCountReadout

/-- At weights two and six, strict tolerance-two windows separate the outcomes even
though their endpoints meet at four. -/
theorem touching_windows (experiment : QueryExperiment 8 Unit)
    (estimate : PolynomialWorkspace (Fin 8) Unit → ℝ) :
    Disjoint (withCountWindow experiment estimate 2 2).event
      (withCountWindow experiment estimate 6 2).event :=
  count_windows_disjoint experiment estimate (by norm_num)

/-- An experiment accurate on weights two and six with error one quarter has a positive
query lower bound for its unchanged oracle word. -/
theorem concrete_count_bound (experiment : QueryExperiment 8 Unit)
    (estimate : PolynomialWorkspace (Fin 8) Unit → ℝ)
    (success : ∀ X : Fin 8 → Bool, weight X = 2 ∨ weight X = 6 →
      1 - (1 / 4 : ℝ) ≤
        (withCountWindow experiment estimate (weight X) 2).acceptance X) :
    Real.sqrt (1 / 8) / 2 ≤ (experiment.queries : ℝ) := by
  have h := approximate_count_query_lower (t := 2) (u := 6) (delta := 2) (error := 1 / 4)
    experiment estimate (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) success
  norm_num [Nat.dist] at h ⊢
  exact h

end QatlibTests.QMedianCountReadout
