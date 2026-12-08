/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BQPvsPHRaz18.OracleSep.ClippingScore

@[expose] public section

/-! Ordinary consumer for the positive-register rounded Forrelation lower bound. -/

namespace QatlibTests.RazTalClipping

open MeasureTheory
open Qatlib.Papers.BQPvsPHRaz18.OracleSep.SourceModel
open Qatlib.Papers.BQPvsPHRaz18.OracleSep

set_option autoImplicit false
set_option warningAsError true

/-- The source score at the fixed positive-size Gaussian scale has mean at least ε/2. -/
theorem source_rounded_lower (n : ℕ) (hn : 1 ≤ n) :
    eps n / 2 ≤ ∫ b, scoreSigns (fun i => b (Sum.inl i)) (fun j => b (Sum.inr j))
      ∂forrelD n (eps n) := by
  simpa only [rounded_score_eq_source] using fixed_rounded_score_lower hn

end QatlibTests.RazTalClipping
