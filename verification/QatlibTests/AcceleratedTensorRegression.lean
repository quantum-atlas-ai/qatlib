/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.FasterTensor26.ProjectionCosts

set_option warningAsError true

namespace QatlibTests.AcceleratedTensorRegression

open Qatlib.Papers.FasterTensor26.ProjectionCosts

/-- A consumer can convert the two supplied masses into distinct detection outcomes. -/
theorem classify_certified_masses {null signal cutoff : ℝ} (h₀ : null < cutoff)
    (h₁ : cutoff ≤ signal) :
    classicalDetect null cutoff = false ∧ classicalDetect signal cutoff = true :=
  classical_detection h₀ h₁

end QatlibTests.AcceleratedTensorRegression
