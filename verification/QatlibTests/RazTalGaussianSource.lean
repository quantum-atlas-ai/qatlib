/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.GaussianScore
public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.ConditionalRounding

@[expose] public section

/-! Ordinary consumers for the Gaussian score and the rounding sign in the fixed Raz–Tal report. -/

namespace QatlibTests.RazTalGaussianSource

open MeasureTheory
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel
open Qatlib.Papers.BQPvsPHRaz18.OracleSep

set_option autoImplicit false
set_option warningAsError true

/-- The integral in §6 has the declared value with the actual fixed scale. -/
theorem source_score (n : ℕ) :
    (∫ z : EuclideanSpace ℝ (PIdx n), score z ∂(gaussianForrelation n (eps n))) = eps n :=
  fixed_score_mean n

/-- A positive saturated input gives the positive decoded sign under the source rule. -/
theorem source_positive_sign : (∫ b, signVal b ∂roundingCoin 1) = 1 := by
  simpa [trnc] using rounding_expectation 1

/-- The locked coordinate law gives the opposite decoded sign at that same input. -/
theorem locked_positive_input :
    (∫ b, signVal b ∂coin ((1 + trnc 1) / 2)) = -1 := by
  simpa [trnc] using locked_rounding_expectation 1

/-- The full rounded source law has the clipped Gaussian expectation in Eq. (2). -/
theorem source_rounding (n : ℕ) (f : (PIdx n → Bool) → ℝ) :
    (∫ b, mlext f (fun i => signVal (b i)) ∂forrelD n (eps n)) =
      ∫ z : EuclideanSpace ℝ (PIdx n), mlext f (fun i => trnc (z i))
        ∂gaussianForrelation n (eps n) :=
  fixed_rounding_identity n f

end QatlibTests.RazTalGaussianSource
