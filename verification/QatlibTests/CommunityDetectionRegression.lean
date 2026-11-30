/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuarticSBM25.Detection

set_option warningAsError true

namespace QatlibTests.CommunityDetectionRegression

open Qatlib.Concepts.MarginalSBM.MarginalModel
open Qatlib.Papers.QuarticSBM25.Detection
open scoped BigOperators

/-- The ordinary consumer can average out the only free label. -/
theorem residual_signal_zero (fixed : Fin 3 → Fin 2) :
    (∑ free, edgeSignal (Fin.cons free fixed)) = 0 :=
  sum_with_free_label_eq_zero fixed

end QatlibTests.CommunityDetectionRegression
