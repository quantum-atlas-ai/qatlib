/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QLSAScatter15.MainResults.SpectralSuccess
import Mathlib.Tactic.NormNum

/-! Strict consumer of a nontrivial rotation with spectral value two. -/

set_option warningAsError true

open Qatlib.Papers.QLSAScatter15.MainResults

namespace QatlibTests.QLSAScatter15SpectralSuccess

example : spectralMass (inverseRotationBranch 1 (fun _ : Unit => 2) (fun _ => 1)) = 1 / 4 := by
  rw [inverse_rotation_mass]
  norm_num

example : |1 / (2 : ℝ)| < 1 := by
  exact inverse_rotation_guard (ι := Unit) (minimum := 2) (by norm_num) (by norm_num)
    (fun _ => 2) (by intro j; norm_num) ()

end QatlibTests.QLSAScatter15SpectralSuccess
