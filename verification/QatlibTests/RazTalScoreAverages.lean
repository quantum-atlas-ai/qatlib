/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.ScoreExpectations

@[expose] public section

/-! Ordinary consumers of the uniform and rounded Forrelation expectations. -/

namespace QatlibTests.RazTalScoreAverages

open MeasureTheory
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel
open Qatlib.Papers.BQPvsPHRaz18.OracleSep

set_option autoImplicit false
set_option warningAsError true

/-- The original pair of sign tables has zero mean under true uniform sampling. -/
theorem source_uniform_expectation (n : ℕ) :
    (∫ b, scoreSigns (fun i => b (Sum.inl i)) (fun j => b (Sum.inr j))
      ∂uniformSigns (PIdx n)) = 0 := by
  simpa only [rounded_score_eq_source] using uniform_score_mean n

/-- The source signed gap transfers to the affine acceptance values with the factor of one half. -/
theorem source_affine_gap (n : ℕ) (hn : 1 ≤ n) :
    eps n / 4 ≤
      (∫ b, (1 + scoreSigns (fun i => b (Sum.inl i)) (fun j => b (Sum.inr j))) / 2
        ∂forrelD n (eps n)) -
      ∫ b, (1 + scoreSigns (fun i => b (Sum.inl i)) (fun j => b (Sum.inr j))) / 2
        ∂uniformSigns (PIdx n) := by
  simpa only [rounded_score_eq_source] using affine_score_gap n hn

end QatlibTests.RazTalScoreAverages
